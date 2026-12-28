/* Independent re-check of the brute-force range, written separately from sieve.c.
   Works with X = 2x+k-1 (odd) and F(X) = prod_{i=1}^{k/2} (X^2-(2i-1)^2) + 2^k = 4^{k/2}(P_k(x)+1).
   Different primes (the 24 primes after 3000, one prime per pattern), squares found by a table of
   all t^2 mod p (not Euler's criterion), patterns indexed by i where X = Xlo + 2i.
   Prints every X that is a square modulo all 24+40 primes, then a summary line.
   Usage: check_sieve k xlo xhi      (covers x in [xlo, xhi])                                     */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

#define NP 24
#define NQ 40
static int isprime(long n){ if(n<2) return 0; for(long d=2;d*d<=n;d++) if(n%d==0) return 0; return 1; }

/* table ok[t] for t = X mod p : F(X) mod p is a square (0 included) */
static unsigned char *table(long p, int k){
    unsigned char *sq = calloc(p,1), *ok = malloc(p);
    for(long t=0;t<p;t++) sq[(t*t)%p]=1;
    long two = 1; for(int i=0;i<k;i++) two = two*2%p;
    for(long X=0;X<p;X++){
        long v=1, X2=X*X%p;
        for(long i=1;i<=k/2;i++){ long o=(2*i-1)%p; v = v*((X2 - o*o%p + p)%p)%p; }
        ok[X] = sq[(v+two)%p];
    }
    free(sq); return ok;
}

int main(int argc,char**argv){
    if(argc<4){ fprintf(stderr,"usage: check_sieve k xlo xhi\n"); return 2; }
    int k=atoi(argv[1]); uint64_t xlo=strtoull(argv[2],0,10), xhi=strtoull(argv[3],0,10);
    uint64_t Xlo = 2*xlo + k - 1, n = xhi - xlo + 1;      /* X = Xlo + 2i, i in [0,n) */
    long P[NP+NQ]; int c=0;
    for(long p=3001; c<NP+NQ; p+=2) if(isprime(p)) P[c++]=p;
    /* pattern for prime p over i: bit i <-> ok[(Xlo+2i) mod p]; period p in i */
    uint64_t *B[NP]; uint64_t off[NP];
    for(int a=0;a<NP;a++){
        long p=P[a]; unsigned char *ok=table(p,k);
        uint64_t nb=p+128; B[a]=calloc(nb/64+2,8);
        uint64_t x0 = Xlo % p;
        for(uint64_t i=0;i<nb;i++) if(ok[(x0+2*(i%p))%p]) B[a][i>>6]|=1ULL<<(i&63);
        free(ok); off[a]=0;
    }
    unsigned char *T[NQ]; for(int b=0;b<NQ;b++) T[b]=table(P[NP+b],k);
    uint64_t pass=0, surv=0;
    for(uint64_t i0=0;i0<n;i0+=64){
        uint64_t w=~0ULL;
        for(int a=0;a<NP;a++){
            uint64_t o=off[a], q=o>>6, s=o&63;
            w &= s ? (B[a][q]>>s)|(B[a][q+1]<<(64-s)) : B[a][q];
            off[a]+=64; while(off[a]>=(uint64_t)P[a]) off[a]-=P[a];
        }
        while(w){
            int b0=__builtin_ctzll(w); w&=w-1;
            uint64_t i=i0+b0; if(i>=n) break;
            uint64_t X=Xlo+2*i; pass++;
            int ok=1; for(int b=0;b<NQ&&ok;b++) ok=T[b][X%P[NP+b]];
            if(ok){ surv++; printf("SURVX %llu x=%llu\n",(unsigned long long)X,(unsigned long long)((X-k+1)/2)); }
        }
    }
    printf("CHECKDONE k=%d x=[%llu,%llu] X=[%llu,%llu] primes %ld..%ld pass=%llu survivors=%llu\n",
        k,(unsigned long long)xlo,(unsigned long long)xhi,(unsigned long long)Xlo,
        (unsigned long long)(Xlo+2*(n-1)),P[0],P[NP+NQ-1],(unsigned long long)pass,(unsigned long long)surv);
    return 0;
}
