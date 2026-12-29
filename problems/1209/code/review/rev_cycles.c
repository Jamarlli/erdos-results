/* Reviewer: odd primes p <= B whose sequence x_k = 2^(2^k) mod p satisfies
   x_{K+12} = x_K with K = 24 (>= v2(p-1) >= a_p for p <= 1e7), i.e. eventual period | 12.
   Prints p and x_K..x_{K+11} (the value for k = K+j, j = 0..11, i.e. class (K+j) mod 12). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc,char**argv){
  long B=atol(argv[1]); char*c=calloc(B+1,1);
  for(long i=2;i*i<=B;i++) if(!c[i]) for(long j=i*i;j<=B;j+=i) c[j]=1;
  for(long p=3;p<=B;p+=2){ if(c[p]) continue;
    uint64_t x=2%p, v[40];
    for(int k=0;k<40;k++){ v[k]=x; x=x*x%p; }
    if(v[24]==v[36] && v[25]==v[37]){
      printf("%ld",p); for(int j=0;j<12;j++) printf(" %lu",(unsigned long)v[24+j]); printf("\n"); }
  }
  return 0;}
