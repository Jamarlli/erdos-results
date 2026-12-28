/* Illustration only (not used in any proof).
 * For each integer m in [X, 2X) let r(m) be the least H such that
 * tau(m+1), ..., tau(m+H) are NOT pairwise distinct (so the window of
 * length r(m)-1 is the longest distinct prefix).  Prints the histogram
 * of r(m), capped at RMAX (values >= RMAX are lumped into RMAX).
 * tau is computed from a smallest-prime-factor sieve.
 * Usage: first_repeat X   (X <= 10^8)
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define RMAX 40

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: %s X\n", argv[0]); return 1; }
    long X = atol(argv[1]);
    long N = 2 * X + RMAX + 2;
    unsigned int *spf = calloc(N + 1, sizeof(unsigned int));
    unsigned short *tau = calloc(N + 1, sizeof(unsigned short));
    if (!spf || !tau) { fprintf(stderr, "alloc\n"); return 1; }
    for (long i = 2; i <= N; i++)
        if (!spf[i])
            for (long j = i; j <= N; j += i)
                if (!spf[j]) spf[j] = (unsigned int)i;
    tau[1] = 1;
    for (long n = 2; n <= N; n++) {
        long m = n, t = 1;
        while (m > 1) {
            long p = spf[m], e = 0;
            while (m % p == 0) { m /= p; e++; }
            t *= (e + 1);
        }
        tau[n] = (unsigned short)t;
    }
    long hist[RMAX + 1];
    memset(hist, 0, sizeof hist);
    for (long m = X; m < 2 * X; m++) {
        int r = RMAX;
        for (int j = 2; j < RMAX; j++) {      /* does m+j repeat an earlier value? */
            int rep = 0;
            for (int i = 1; i < j; i++)
                if (tau[m + i] == tau[m + j]) { rep = 1; break; }
            if (rep) { r = j; break; }
        }
        hist[r]++;
    }
    printf("# X=%ld  histogram of r(m) for m in [X,2X); r=%d means >=%d\n", X, RMAX, RMAX);
    for (int r = 2; r <= RMAX; r++)
        if (hist[r]) printf("%d %ld\n", r, hist[r]);
    return 0;
}
