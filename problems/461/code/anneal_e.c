/* Annealing for B_K(t) = min over n of #{m in [n+1,n+t] : s_t(m) >= t/K}.
 * Same configuration encoding as anneal.c (offset o_p = -(n+1) mod p^{e_p}).
 * f(n,t) >= #{s >= t} (K=1), and f >= B_K/(K/2+1); YES <=> B_K >= c t for some fixed K.
 * usage: anneal_e t K iters T0 T1 seed > out    (output format as anneal.c, header "t B")
 *        iters = "sSECS": wall-clock budget (temperature scheduled by elapsed time); SIGTERM stops early.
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

int t, np; int *pr, *ep; long *qp; long *off; double *lp; double *L; double thr; int B;
int *aff; int naff;

static int vp(int j, long o, int i){
    int v=0; long pk=pr[j];
    for(int k=1;k<=ep[j];k++){ if(((i - o)%pk+pk)%pk==0){ v=k; pk*=pr[j]; } else break; }
    return v;
}
static void apply(int j, long newo){
    int p=pr[j]; long o=off[j]; naff=0;
    int a=(int)(((o%p)+p)%p), b=(int)(((newo%p)+p)%p);
    for(int i=a;i<t;i+=p) aff[naff++]=i;
    if(b!=a) for(int i=b;i<t;i+=p) aff[naff++]=i;
    for(int x=0;x<naff;x++){
        int i=aff[x]; int v0=vp(j,o,i), v1=vp(j,newo,i);
        if(v0==v1) continue;
        int was = L[i]>=thr; L[i] += (v1-v0)*lp[j]; int now = L[i]>=thr;
        B += now-was;
    }
    off[j]=newo;
}
int main(int argc,char**argv){
    if(argc<7){fprintf(stderr,"usage\n");return 1;}
    t=atoi(argv[1]); double K=atof(argv[2]); double budget=0; long iters; if(argv[3][0]=='s'){ budget=atof(argv[3]+1); iters=1L<<62; } else iters=atol(argv[3]);
    signal(SIGTERM,onterm); double tstart=now(), frac=0; double T0=atof(argv[4]), T1=atof(argv[5]);
    rs=strtoull(argv[6],0,10)*2654435761ULL+777; for(int k=0;k<10;k++)rnd();
    thr = log((double)t/K) - 1e-9;
    char *sieve=calloc(t+1,1); pr=malloc(sizeof(int)*(t+1)); ep=malloc(sizeof(int)*(t+1)); qp=malloc(sizeof(long)*(t+1)); off=malloc(sizeof(long)*(t+1)); lp=malloc(sizeof(double)*(t+1));
    np=0; for(int i=2;i<t;i++){ if(!sieve[i]){ pr[np]=i; long q=1; int e=0; while(q<t){q*=i;e++;} ep[np]=e; qp[np]=q; lp[np]=log((double)i); np++; for(long k=(long)i*i;k<t;k+=i) sieve[k]=1; } }
    for(int j=0;j<np;j++) off[j]=(long)(rnd()%qp[j]);
    L=calloc(t,sizeof(double)); aff=malloc(sizeof(int)*2*t);
    for(int i=0;i<t;i++){ double s=0; for(int j=0;j<np;j++) s+=vp(j,off[j],i)*lp[j]; L[i]=s; }
    B=0; for(int i=0;i<t;i++) B += L[i]>=thr;
    int best=B; long *boff=malloc(sizeof(long)*np); memcpy(boff,off,sizeof(long)*np);
    for(long it=0; it<iters && !stop; it++){
        if(budget>0){ if((it&1023)==0){ frac=(now()-tstart)/budget; if(frac>=1) break; } } else frac=(double)it/iters;
        double T = T0*pow(T1/T0,frac);
        int j=(int)(rnd()%np); long newo;
        if(urand()<0.5) newo=(long)(rnd()%qp[j]);
        else { int i=(int)(rnd()%t); long q=qp[j]; long r=(long)(rnd()%(q/pr[j])); newo=(i + r*pr[j])%q; }
        if(newo==off[j]) continue;
        long oldo=off[j]; int b0=B; apply(j,newo); int d=B-b0;
        if(d<=0 || urand()<exp(-d/T)){ if(B<best){best=B; memcpy(boff,off,sizeof(long)*np);} }
        else apply(j,oldo);
        if((it & 0xFFFFF)==0){ /* resync floating sums */
            for(int i=0;i<t;i++){ double s=0; for(int jj=0;jj<np;jj++) s+=vp(jj,off[jj],i)*lp[jj]; L[i]=s; }
            B=0; for(int i=0;i<t;i++) B += L[i]>=thr; }
    }
    printf("%d %d\n",t,best);
    for(int j=0;j<np;j++) printf("%d %ld %ld\n",pr[j],qp[j],boff[j]);
    fprintf(stderr,"t=%d K=%g best B=%d ratio=%.4f\n",t,K,best,(double)best/t);
    return 0;
}
