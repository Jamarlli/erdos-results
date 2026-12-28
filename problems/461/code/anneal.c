/* Simulated annealing for min_n f(n,t), Erdos #461.
 * Configuration: for each prime p<t an offset o_p in [0, p^{e_p}), p^{e_p} = least power >= t.
 * Position i (0..t-1) stands for m = n+1+i, and p^k | m  <=>  i == o_p (mod p^k), k <= e_p.
 * (o_p = -(n+1) mod p^{e_p}; the gcd(m, M_t) reduction makes truncation at e_p exact.)
 * f = number of distinct valuation profiles = number of distinct gcd(m, M_t).
 * Profiles are hashed additively with random 64-bit weights.
 *
 * usage: anneal t iters T0 T1 seed [init_file] > out
 *        iters = "sSECS" uses a wall-clock budget instead (schedule by elapsed time);
 *        SIGTERM stops early and still prints the best configuration.
 * output: "t f" then one line per prime "p q o".
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <signal.h>
#include <time.h>
static volatile sig_atomic_t stop=0;
static void onterm(int sg){ (void)sg; stop=1; }
static double now(void){ struct timespec ts; clock_gettime(CLOCK_MONOTONIC,&ts); return ts.tv_sec+1e-9*ts.tv_nsec; }

static uint64_t rs;
static inline uint64_t rnd(void){ rs ^= rs<<13; rs ^= rs>>7; rs ^= rs<<17; return rs; }
static inline double urand(void){ return (rnd()>>11)*(1.0/9007199254740992.0); }

int t, np;
int *pr, *ep; long *qp; long *off;
uint64_t **g;          /* g[j][v] = cumulative hash weight for valuation v of prime j */
uint64_t *H;           /* hash of position i */
/* open addressing hash table: key -> count */
int TS; uint64_t *tk; int *tc; int f; int used;

static int vp(int j, long o, int i){ /* valuation of position i for prime j with offset o */
    int v=0; long pk=pr[j];
    for(int k=1;k<=ep[j];k++){ if(((i - o)%pk+pk)%pk==0){ v=k; pk*=pr[j]; } else break; }
    return v;
}
static inline unsigned slot(uint64_t key){ return (unsigned)((key*0x9E3779B97F4A7C15ULL)>>32) & (TS-1); }
static void tinc(uint64_t key){
    unsigned s=slot(key);
    while(tc[s]>=0 && tk[s]!=key) s=(s+1)&(TS-1);
    if(tc[s]<0){ tk[s]=key; tc[s]=0; used++; }
    if(tc[s]==0) f++;
    tc[s]++;
}
static void tdec(uint64_t key){
    unsigned s=slot(key);
    while(tk[s]!=key || tc[s]<0) s=(s+1)&(TS-1);
    tc[s]--; if(tc[s]==0) f--;
}
/* note: entries with count 0 stay as tombstones (key kept) — fine, table is large */

int *aff; int naff;
static void apply(int j, long newo){
    /* positions affected: i == off[j] mod p  or  i == newo mod p */
    int p=pr[j]; long o=off[j];
    naff=0;
    int a=(int)(((o%p)+p)%p), b=(int)(((newo%p)+p)%p);
    for(int i=a;i<t;i+=p) aff[naff++]=i;
    if(b!=a) for(int i=b;i<t;i+=p) aff[naff++]=i;
    for(int x=0;x<naff;x++){
        int i=aff[x];
        int v0=vp(j,o,i), v1=vp(j,newo,i);
        if(v0==v1) continue;
        tdec(H[i]);
        H[i] += g[j][v1]-g[j][v0];
        tinc(H[i]);
    }
    off[j]=newo;
}

int main(int argc,char**argv){
    if(argc<6){fprintf(stderr,"usage\n");return 1;}
    t=atoi(argv[1]); double budget=0; long iters; if(argv[2][0]=='s'){ budget=atof(argv[2]+1); iters=1L<<62; } else iters=atol(argv[2]);
    signal(SIGTERM,onterm); double tstart=now(), frac=0; double T0=atof(argv[3]), T1=atof(argv[4]);
    rs=strtoull(argv[5],0,10)*2654435761ULL+12345; for(int k=0;k<10;k++)rnd();
    char *sieve=calloc(t+1,1); pr=malloc(sizeof(int)*(t+1)); ep=malloc(sizeof(int)*(t+1)); qp=malloc(sizeof(long)*(t+1)); off=malloc(sizeof(long)*(t+1));
    np=0; for(int i=2;i<t;i++){ if(!sieve[i]){ pr[np]=i; long q=1; int e=0; while(q<t){q*=i;e++;} ep[np]=e; qp[np]=q; np++; for(long k=(long)i*i;k<t;k+=i) sieve[k]=1; } }
    g=malloc(sizeof(uint64_t*)*np);
    for(int j=0;j<np;j++){ g[j]=malloc(sizeof(uint64_t)*(ep[j]+1)); g[j][0]=0; for(int k=1;k<=ep[j];k++) g[j][k]=g[j][k-1]+rnd(); }
    /* init offsets */
    for(int j=0;j<np;j++) off[j]=(long)(rnd()%qp[j]);
    if(argc>6){ FILE*fi=fopen(argv[6],"r"); int tt,ff; if(fscanf(fi,"%d %d",&tt,&ff)!=2||tt!=t){fprintf(stderr,"bad init\n");return 1;}
        int p; long q,o; while(fscanf(fi,"%d %ld %ld",&p,&q,&o)==3){ for(int j=0;j<np;j++) if(pr[j]==p) off[j]=o; } fclose(fi); }
    TS=1; while(TS<8*t) TS<<=1; tk=malloc(sizeof(uint64_t)*TS); tc=malloc(sizeof(int)*TS);
    H=calloc(t,sizeof(uint64_t)); aff=malloc(sizeof(int)*2*t);
    for(int s=0;s<TS;s++) tc[s]=-1;
    for(int i=0;i<t;i++){ uint64_t h=0; for(int j=0;j<np;j++){ int v=vp(j,off[j],i); h+=g[j][v]; } H[i]=h; }
    f=0; used=0; for(int i=0;i<t;i++) tinc(H[i]);
    int best=f; long *boff=malloc(sizeof(long)*np); memcpy(boff,off,sizeof(long)*np);
    long rebuild=0;
    for(long it=0; it<iters && !stop; it++){
        if(budget>0){ if((it&1023)==0){ frac=(now()-tstart)/budget; if(frac>=1) break; } }
        else frac=(double)it/iters;
        double T = T0*pow(T1/T0,frac);
        int j = (int)(rnd()%np);
        long newo;
        double u=urand();
        if(u<0.5) newo=(long)(rnd()%qp[j]);
        else { /* align: make prime j divide a chosen position i, keeping deeper structure random */
            int i=(int)(rnd()%t); long q=qp[j]; long r=(long)(rnd()%(q/pr[j]));
            newo = (i + r*pr[j])%q; }
        if(newo==off[j]) continue;
        long oldo=off[j]; int f0=f;
        apply(j,newo);
        int d=f-f0;
        if(d<=0 || urand()<exp(-d/T)){
            if(f<best){best=f; memcpy(boff,off,sizeof(long)*np);}
        } else apply(j,oldo);
        if(used>TS/2){ /* rebuild table to clear tombstones */
            rebuild++; for(int s=0;s<TS;s++) tc[s]=-1; f=0; used=0; for(int i=0;i<t;i++) tinc(H[i]); }
    }
    printf("%d %d\n",t,best);
    for(int j=0;j<np;j++) printf("%d %ld %ld\n",pr[j],qp[j],boff[j]);
    fprintf(stderr,"t=%d best f=%d ratio=%.4f\n",t,best,(double)best/t);
    return 0;
}
