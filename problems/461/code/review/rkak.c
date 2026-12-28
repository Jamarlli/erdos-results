/* Referee Problem-K local search (own code): residues a_p for primes sqrt(t) < p < t,
 * minimise |union {i in [0,t): i = a_p mod p}|. Greedy best-response sweeps with random
 * restarts + random kicks; prints best |U| and the residues, then recounts |U| from scratch.
 * usage: rkak t seconds seed */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <time.h>
static unsigned long long s;
static unsigned long long r(void){ s^=s<<13; s^=s>>7; s^=s<<17; return s; }
int main(int c,char**v){
  int t=atoi(v[1]); double sec=atof(v[2]); s=atoll(v[3])*7919+1;
  int pr[200000],np=0; for(int p=2;p<t;p++){int ok=1; for(int q=2;q*q<=p;q++) if(p%q==0){ok=0;break;} if(ok && (long)p*p>t) pr[np++]=p;}
  int *a=malloc(np*sizeof(int)),*best=malloc(np*sizeof(int)),*cov=calloc(t,sizeof(int)); int bestU=t+1;
  clock_t st=clock();
  while((double)(clock()-st)/CLOCKS_PER_SEC<sec){
    for(int i=0;i<t;i++) cov[i]=0;
    for(int j=0;j<np;j++){a[j]=r()%pr[j]; for(int i=a[j];i<t;i+=pr[j]) cov[i]++;}
    for(int kick=0;kick<60;kick++){
      int improved=1;
      while(improved){ improved=0;
        for(int j=0;j<np;j++){ int p=pr[j];
          for(int i=a[j];i<t;i+=p) cov[i]--;
          int bb=a[j],bc=1<<30;
          for(int x=0;x<p;x++){ int cst=0; for(int i=x;i<t;i+=p) if(cov[i]==0) cst++; if(cst<bc){bc=cst;bb=x;} }
          for(int i=a[j];i<t;i+=p) ;
          int old=0; for(int i=a[j];i<t;i+=p) if(cov[i]==0) old++;
          if(bc<old){a[j]=bb; improved=1;}
          for(int i=a[j];i<t;i+=p) cov[i]++;
        }
      }
      int U=0; for(int i=0;i<t;i++) if(cov[i]) U++;
      if(U<bestU){bestU=U; for(int j=0;j<np;j++) best[j]=a[j];}
      for(int k=0;k<np/20+1;k++){ int j=r()%np; for(int i=a[j];i<t;i+=pr[j]) cov[i]--; a[j]=r()%pr[j]; for(int i=a[j];i<t;i+=pr[j]) cov[i]++; }
    }
  }
  char *u=calloc(t,1); int U=0; for(int j=0;j<np;j++) for(int i=best[j];i<t;i+=pr[j]) if(!u[i]){u[i]=1;U++;}
  printf("t=%d primes=%d best|U|=%d recount=%d ratio=%.4f\n",t,np,bestU,U,(double)U/t);
  return 0;
}
