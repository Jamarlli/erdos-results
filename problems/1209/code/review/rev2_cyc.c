/* Second review, #1209 Remark C. For each odd prime p <= B (sieve), iterate
   x_0 = 2, x_{k+1} = x_k^2 mod p up to k = 36. The tail of 2^(2^k) mod p has length
   v2(ord_p 2) <= v2(p-1) <= 23 for p <= 10^7, so x_24 is on the cycle, and the cycle
   length divides 12 iff x_24 == x_36. Print "p x_24 ... x_35" for those p
   (x_{24+j} is the value for k = j mod 12, since 24 = 0 mod 12). */
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) {
  long B = atol(argv[1]);
  char *c = calloc(B + 1, 1);
  for (long i = 2; i * i <= B; i++) if (!c[i]) for (long j = i * i; j <= B; j += i) c[j] = 1;
  long cnt = 0;
  for (long p = 3; p <= B; p++) {
    if (c[p]) continue;
    unsigned long long x[37]; x[0] = 2 % p;
    for (int k = 1; k <= 36; k++) x[k] = x[k - 1] * x[k - 1] % p;
    if (x[24] == x[36]) {
      printf("%ld", p);
      for (int j = 24; j < 36; j++) printf(" %llu", x[j]);
      printf("\n"); cnt++;
    }
  }
  fprintf(stderr, "odd primes with cycle | 12: %ld\n", cnt);
  return 0;
}
