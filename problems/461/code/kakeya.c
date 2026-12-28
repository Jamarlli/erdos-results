/* "Kakeya" sub-problem: choose a_p mod p for primes p in (lo, t) to minimise
 * |U| = |union over p of {i in [0,t): i = a_p mod p}|.
 * usage: kakeya t lo iters T0 T1 seed [outfile]     (lo = 0 means lo = sqrt t)
 *        iters = "sSECS": wall-clock budget, temperature scheduled by elapsed time.
 * prints best |U| and |U|/t; if outfile is given, writes the best residues there
 * (first line "t lo_used #primes best|U|", then one line "p a_p" per prime), for kcheck.py.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <time.h>
static double now(void){ struct timespec ts; clock_gettime(CLOCK_MONOTONIC,&ts); return ts.tv_sec+1e-9*ts.tv_nsec; }
static uint64_t rs;
static inline uint64_t rnd(void){ rs ^= rs<<13; rs ^= rs>>7; rs ^= rs<<17; return rs; }
static inline double urand(void){ return (rnd()>>11)*(1.0/9007199254740992.0); }
int main(int argc,char**argv){
    int t=atoi(argv[1]); double lo=atof(argv[2]); double budget=0; long iters; if(argv[3][0]=='s'){ budget=atof(argv[3]+1); iters=1L<<62; } else iters=atol(argv[3]); double tstart=now(), frac=0; long done=0; double T0=atof(argv[4]),T1=atof(argv[5]);
    rs=strtoull(argv[6],0,10)*2654435761ULL+99; for(int k=0;k<10;k++) rnd();
    if(lo<=0) lo=sqrt((double)t);
    char*sv=calloc(t+1,1); int*pr=malloc(sizeof(int)*t); int np=0;
    for(int i=2;i<t;i++){ if(!sv[i]){ if(i>lo) pr[np++]=i; for(long k=(long)i*i;k<t;k+=i) sv[k]=1; } }
    int*a=malloc(sizeof(int)*np); int*cov=calloc(t,sizeof(int)); int U=0;
    for(int j=0;j<np;j++){ a[j]=(int)(rnd()%pr[j]); for(int i=a[j];i<t;i+=pr[j]){ if(cov[i]++==0) U++; } }
    int best=U; int*ba=malloc(sizeof(int)*np); for(int j=0;j<np;j++) ba[j]=a[j];
    for(long it=0;it<iters;it++){
        if(budget>0){ if((it&1023)==0){ frac=(now()-tstart)/budget; if(frac>=1) break; } } else frac=(double)it/iters;
        done=it+1;
        double T=T0*pow(T1/T0,frac);
        int j=(int)(rnd()%np); int p=pr[j]; int na;
        if(urand()<0.5) na=(int)(rnd()%p); else { int i=(int)(rnd()%t); na=i%p; } /* align with a covered or random point */
        if(na==a[j]) continue;
        int d=0;
        for(int i=a[j];i<t;i+=p){ if(--cov[i]==0) d--; }
        for(int i=na;i<t;i+=p){ if(cov[i]++==0) d++; }
        if(d<=0 || urand()<exp(-d/T)){ a[j]=na; U+=d; if(U<best){ best=U; for(int k=0;k<np;k++) ba[k]=a[k]; } }
        else { for(int i=na;i<t;i+=p) cov[i]--; for(int i=a[j];i<t;i+=p) cov[i]++; }
    }
    printf("t=%d lo=%.1f primes=%d iters=%ld best|U|=%d ratio=%.4f\n",t,lo,np,done,best,(double)best/t);
    if(argc>7){ FILE*fo=fopen(argv[7],"w"); if(!fo){ perror("outfile"); return 1; }
        fprintf(fo,"%d %.6f %d %d\n",t,lo,np,best); for(int j=0;j<np;j++) fprintf(fo,"%d %d\n",pr[j],ba[j]); fclose(fo); }
    return 0;
}
