/* Reviewer's closure: start from an input table N[0..9999] (one "n value" per line),
   apply MacNeish P, Wilson C1 (Thm 2.3) and C2 (Thm 2.4) in increasing n, iterated,
   and print the closed table "n value". Independent of the author's propagate.c.
   C1: N(mq+r) >= min(N(q)-1, N(m), N(m+1), N(r)), 0<=r<=q.
   C2: N(mq+r+s) >= min(N(q)-2, N(m), N(m+1), N(m+2), N(r), N(s)), 0<=r,s<=q.
   N(0), N(1) = infinity (trivial TDs). m >= 1, q >= 2. */
#include <stdio.h>
#include <stdlib.h>
#define MAXN 10000
#define INF 1000000
static int N[MAXN];
static int mn(int a,int b){return a<b?a:b;}
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); int n,v; for(n=0;n<MAXN;n++) N[n]=0;
  while(fscanf(f,"%d %d",&n,&v)==2) if(n>=0&&n<MAXN&&v>N[n]) N[n]=v;
  N[0]=N[1]=INF;
  for(n=2;n<MAXN;n++){
    int best=N[n];
    for(int a=2;a*a<=n;a++) if(n%a==0){int b=n/a; int x=mn(N[a],N[b]); if(x>best) best=x;}
    for(int q=2;q<n;q++){
      int base1=N[q]-1; if(base1<=best) continue;
      /* C1 */
      for(int m=n/q-1;m<=n/q;m++){ if(m<1) continue; int r=n-m*q; if(r<0||r>q) continue;
        int x=mn(mn(base1,N[m]),mn(N[m+1],N[r])); if(x>best) best=x; }
      /* C2 */
      int base2=N[q]-2; if(base2<=best) continue;
      for(int m=n/q-2;m<=n/q;m++){ if(m<1) continue; int R=n-m*q; if(R<0||R>2*q) continue;
        int y=mn(base2,mn(N[m],mn(N[m+1],N[m+2]))); if(y<=best) continue;
        int lo=R-q<0?0:R-q, hi=R<q?R:q;
        for(int r=lo;r<=hi;r++){ int s=R-r; int x=mn(y,mn(N[r],N[s])); if(x>best){best=x; if(best>=y) break;} } }
    }
    N[n]=best;
  }
  for(n=2;n<MAXN;n++) printf("%d %d\n",n,N[n]);
  return 0;
}
