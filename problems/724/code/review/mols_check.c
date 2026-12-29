/* Independent MOLS checker (reviewer). Reads "n m" header, then m squares of n rows,
   lines starting with '#' ignored, from stdin. Checks entries in [0,n), Latin rows/cols,
   pairwise orthogonality, and that exactly m*n*n entries are present. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>
static int next_int(FILE *f, long *v){ int c;
  for(;;){ c=fgetc(f); if(c==EOF) return 0;
    if(c=='#'){ while((c=fgetc(f))!='\n' && c!=EOF); continue; }
    if(c=='-'||isdigit(c)) break; if(!isspace(c)){ fprintf(stderr,"bad char %d\n",c); exit(2);} }
  int neg=(c=='-'); long x=neg?0:c-'0';
  while((c=fgetc(f))!=EOF && isdigit(c)) x=10*x+(c-'0');
  if(c=='#') ungetc(c,f);
  *v=neg?-x:x; return 1; }
int main(void){ long n,m,v; if(!next_int(stdin,&n)||!next_int(stdin,&m)) return 2;
  long N=n*n, tot=m*N; int *A=malloc(sizeof(int)*tot);
  for(long t=0;t<tot;t++){ if(!next_int(stdin,&v)){printf("FAIL short file at %ld\n",t);return 1;}
    if(v<0||v>=n){printf("FAIL out of range\n");return 1;} A[t]=(int)v; }
  if(next_int(stdin,&v)){printf("FAIL trailing data\n");return 1;}
  char *seen=malloc(N>n?N:n);
  for(long a=0;a<m;a++){ int *S=A+a*N;
    for(long i=0;i<n;i++){ memset(seen,0,n); for(long j=0;j<n;j++){ if(seen[S[i*n+j]]++){printf("FAIL row sq%ld\n",a);return 1;} }
      memset(seen,0,n); for(long j=0;j<n;j++){ if(seen[S[j*n+i]]++){printf("FAIL col sq%ld\n",a);return 1;} } } }
  for(long a=0;a<m;a++) for(long b=a+1;b<m;b++){ int *S=A+a*N,*T=A+b*N; memset(seen,0,N);
    for(long t=0;t<N;t++){ long p=(long)S[t]*n+T[t]; if(seen[p]++){printf("FAIL orth %ld %ld\n",a,b);return 1;} } }
  printf("OK n=%ld m=%ld : %ld MOLS of order %ld verified\n",n,m,m,n); return 0; }
