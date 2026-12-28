/* Double-base word length: ell(x) = min number of 3-smooth numbers (2^m 3^n) summing to x.
   Also, for comparison, set "pow2" (ell = binary digit sum).
   Prints, for checkpoints N = 10^k (and 2^k for pow2), the distribution of ell on [1,N]:
   counts of ell == h for each h, plus max level density.
   Usage: ./wordlen smooth23|pow2 Nmax
   Memory: Nmax bytes.  */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage\n"); return 1; }
    int pow2only = (strcmp(argv[1], "pow2") == 0);
    long N = atol(argv[2]);
    unsigned char *ell = malloc(N + 1);
    if (!ell) { fprintf(stderr, "oom\n"); return 1; }
    long A[4000]; int nA = 0;
    for (long p2 = 1; p2 <= N; p2 *= 2) {
        if (pow2only) { A[nA++] = p2; continue; }
        for (long p = p2; p <= N; p *= 3) A[nA++] = p;
    }
    /* sort A ascending */
    for (int i = 0; i < nA; i++) for (int j = i + 1; j < nA; j++) if (A[j] < A[i]) { long t = A[i]; A[i] = A[j]; A[j] = t; }
    ell[0] = 0;
    long cnt[64]; memset(cnt, 0, sizeof cnt);
    long next_ck = 10; int ck_pow2 = pow2only;
    if (ck_pow2) next_ck = 16;
    for (long x = 1; x <= N; x++) {
        int best = 255;
        for (int i = 0; i < nA && A[i] <= x; i++) {
            int v = ell[x - A[i]] + 1;
            if (v < best) best = v;
        }
        ell[x] = (unsigned char)best;
        cnt[best]++;
        if (x == next_ck) {
            double mx = 0; int hmax = 0;
            printf("N=%ld :", x);
            for (int h = 1; h < 64; h++) if (cnt[h]) {
                double d = (double)cnt[h] / x;
                printf(" %d:%.5f", h, d);
                if (d > mx) { mx = d; hmax = h; }
            }
            printf("  | maxlevel h=%d dens=%.5f\n", hmax, mx);
            fflush(stdout);
            next_ck = ck_pow2 ? next_ck * 4 : next_ck * 10;
            if (!ck_pow2 && next_ck > N && x < N) next_ck = N;
        }
    }
    /* write ell to file for later use */
    FILE *f = fopen(argc > 3 ? argv[3] : "/dev/null", "wb");
    if (f) { fwrite(ell, 1, N + 1, f); fclose(f); }
    free(ell);
    return 0;
}
