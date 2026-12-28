/* Brute-force side: for x in [xlo, xhi], test whether P_k(x)+1 can be a square,
   P_k(x) = x(x+1)...(x+k-1).  Only primes p > k are useful (for p <= k, P_k(x) = 0 mod p).
   Stage A: three combined moduli (3 primes each), residues kept incrementally, byte tables.
   Stage B: further primes by division.  Anything passing everything is printed
   ("SURV x") and must be checked exactly elsewhere.
   Usage: sieve k xlo xhi            (64-bit x; xhi < 2^62)                    */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int isprime(int n){ if(n<2) return 0; for(int d=2;d*d<=n;d++) if(n%d==0) return 0; return 1; }

/* is v a square mod p (v in [0,p)) ; 0 counts as square */
static int qr(long v, long p){
    if(v==0) return 1;
    long r=1, b=v%p, e=(p-1)/2;
    while(e){ if(e&1) r=r*b%p; b=b*b%p; e>>=1; }
    return r==1;
}
/* P_k(x)+1 mod p for x mod p */
static long val(long xr, int k, long p){
    long r=1;
    for(int i=0;i<k;i++) r = r*((xr+i)%p)%p;
    return (r+1)%p;
}

#define NA 8      /* combined moduli in stage A (2 primes each) */
#define NB 40     /* primes in stage B */

int main(int argc, char**argv){
    if(argc<4){ fprintf(stderr,"usage: sieve k xlo xhi\n"); return 2; }
    int k = atoi(argv[1]);
    uint64_t xlo = strtoull(argv[2],0,10), xhi = strtoull(argv[3],0,10);
    int pr[NA*2+NB]; int np=0;
    for(int p=10*k+1; np<NA*2+NB; p++) if(isprime(p)) pr[np++]=p;
    /* stage A: periodic bit patterns, bit t of pattern a = [P_k(t)+1 is a square mod both primes] */
    uint64_t M[NA]; uint64_t *A[NA]; uint64_t off[NA];
    for(int a=0;a<NA;a++){
        long p1=pr[2*a],p2=pr[2*a+1];
        M[a]=(uint64_t)(p1*p2);
        uint64_t nw = (M[a]+128)/64+2;
        A[a]=calloc(nw,8);
        unsigned char *o1=malloc(p1),*o2=malloc(p2);
        for(long t=0;t<p1;t++) o1[t]=qr(val(t,k,p1),p1);
        for(long t=0;t<p2;t++) o2[t]=qr(val(t,k,p2),p2);
        for(uint64_t t=0;t<M[a]+128;t++){ uint64_t u=t%M[a];
            if(o1[u%p1]&&o2[u%p2]) A[a][t>>6] |= 1ULL<<(t&63); }
        free(o1);free(o2);
        off[a]=xlo % M[a];
    }
    unsigned char *TB[NB]; long PB[NB];
    for(int b=0;b<NB;b++){ long p=pr[NA*2+b]; PB[b]=p; TB[b]=malloc(p);
        for(long t=0;t<p;t++) TB[b][t]=qr(val(t,k,p),p); }
    uint64_t nsurv=0, nA=0;
    for(uint64_t base=xlo; base<=xhi; base+=64){
        uint64_t w = ~0ULL;
        for(int a=0;a<NA && w;a++){
            uint64_t o=off[a], q=o>>6, s=o&63;
            uint64_t v = s ? (A[a][q]>>s)|(A[a][q+1]<<(64-s)) : A[a][q];
            w &= v;
        }
        for(int a=0;a<NA;a++){ off[a]+=64; if(off[a]>=M[a]) off[a]-=M[a]; }
        while(w){
            int b0=__builtin_ctzll(w); w&=w-1;
            uint64_t x=base+b0; if(x>xhi) break;
            nA++;
            int ok=1;
            for(int b=0;b<NB && ok;b++) ok = TB[b][x%PB[b]];
            if(ok){ nsurv++; printf("SURV %llu\n",(unsigned long long)x); }
        }
    }
    printf("DONE k=%d xlo=%llu xhi=%llu primes=%d..%d stageA_pass=%llu survivors=%llu\n",
        k,(unsigned long long)xlo,(unsigned long long)xhi,pr[0],pr[np-1],
        (unsigned long long)nA,(unsigned long long)nsurv);
    return 0;
}
