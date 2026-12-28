/* Word length ell_A(x) = min number of elements of A summing to x, for several sets A,
   and the distribution of ell_A on [1,N] at checkpoints N = 10^k (and 2^k-ish).
   Sets:
     smooth23  : {2^m 3^n}
     pow2      : {2^m}
     pow2or3   : {2^m} ∪ {3^n}          (O(log x) elements: NOT an essential component by Ruzsa 1987)
     pow235    : {2^m} ∪ {3^n} ∪ {5^k}
     rand<e>   : random set with ~ (log x)^{1+e/10} elements, density P(x in A) = c (log x)^{e/10}/x,
                 plus {1}  (e.g. rand5 -> exponent 1.5)
   Usage: ./wordlen2 SET Nmax [seed]
   Output per checkpoint: N, |A∩[1,N]|, distribution of ell, max level density. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

static unsigned long long rng_state = 88172645463325252ULL;
static double urand(void) {
    rng_state ^= rng_state << 13; rng_state ^= rng_state >> 7; rng_state ^= rng_state << 17;
    return (rng_state >> 11) * (1.0 / 9007199254740992.0);
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage\n"); return 1; }
    const char *set = argv[1];
    long N = atol(argv[2]);
    if (argc > 3) rng_state = strtoull(argv[3], 0, 10) * 2654435761ULL + 1;
    unsigned char *ell = malloc(N + 1);
    long *A = malloc(sizeof(long) * 2000000); int nA = 0;
    if (!ell || !A) { fprintf(stderr, "oom\n"); return 1; }
    char *inA = calloc(N + 1, 1);
    if (!strcmp(set, "smooth23")) {
        for (long p2 = 1; p2 <= N; p2 *= 2) for (long p = p2; p <= N; p *= 3) inA[p] = 1;
    } else if (!strcmp(set, "pow2")) {
        for (long p = 1; p <= N; p *= 2) inA[p] = 1;
    } else if (!strcmp(set, "pow2or3")) {
        for (long p = 1; p <= N; p *= 2) inA[p] = 1;
        for (long p = 1; p <= N; p *= 3) inA[p] = 1;
    } else if (!strcmp(set, "pow235")) {
        for (long p = 1; p <= N; p *= 2) inA[p] = 1;
        for (long p = 1; p <= N; p *= 3) inA[p] = 1;
        for (long p = 1; p <= N; p *= 5) inA[p] = 1;
    } else if (!strncmp(set, "rand", 4)) {
        double e = atof(set + 4) / 10.0;
        inA[1] = 1;
        for (long x = 2; x <= N; x++) {
            double lx = log((double)x);
            double p = (1.0 + e) * pow(lx, e) / x;  /* d/dx (log x)^{1+e} */
            if (urand() < p) inA[x] = 1;
        }
    } else { fprintf(stderr, "unknown set\n"); return 1; }
    for (long x = 1; x <= N; x++) if (inA[x]) A[nA++] = x;
    ell[0] = 0;
    long cnt[256]; memset(cnt, 0, sizeof cnt);
    long next_ck = 10;
    int ia = 0;  /* number of A elements <= x */
    for (long x = 1; x <= N; x++) {
        while (ia < nA && A[ia] <= x) ia++;
        int best = 255;
        for (int i = ia - 1; i >= 0; i--) {   /* largest elements first: often give the min early */
            int v = ell[x - A[i]] + 1;
            if (v < best) { best = v; if (best == 1) break; }
        }
        ell[x] = (unsigned char)best;
        cnt[best]++;
        if (x == next_ck || x == N) {
            double mx = 0; int hmax = 0;
            printf("%s N=%ld |A|=%d :", set, x, ia);
            for (int h = 1; h < 256; h++) if (cnt[h]) {
                double d = (double)cnt[h] / x;
                printf(" %d:%.4f", h, d);
                if (d > mx) { mx = d; hmax = h; }
            }
            printf("  | max level h=%d dens=%.4f\n", hmax, mx);
            fflush(stdout);
            if (x == next_ck) {
                /* checkpoints at 10^k and 3*10^k */
                long t = next_ck; int k = 0; while (t % 10 == 0) { t /= 10; k++; }
                next_ck = (t == 1) ? next_ck * 3 : next_ck / 3 * 10;
            }
        }
    }
    free(ell); free(A); free(inA);
    return 0;
}
