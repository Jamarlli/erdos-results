/* Referee: exhaustive min |R + S| over R subset Z/q with |R| = s, for S = A_q^0 = {0} u {2^m 3^n mod q}
   (or S = {0,1} as negative control).  Translation symmetry: only R containing 0.
   Usage: ref_theoremS_brute q [one]
   Output: q |S| then s:min for s=1..q-1, and min slack vs c(r). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>

static inline uint64_t rot(uint64_t x, int k, int q, uint64_t full) {
    if (k == 0) return x;
    return ((x << k) | (x >> (q - k))) & full;
}

int main(int argc, char **argv) {
    int q = atoi(argv[1]);
    int one = argc > 2 && strcmp(argv[2], "one") == 0;
    int inS[64] = {0};
    inS[0] = 1;
    if (one) inS[1 % q] = 1;
    else {
        /* 2^m 3^n mod q by repeated multiplication, m,n < 3q (covers preperiod + period) */
        long p2 = 1 % q;
        for (int m = 0; m < 3 * q; m++) {
            long v = p2;
            for (int n = 0; n < 3 * q; n++) { inS[v] = 1; v = (v * 3) % q; }
            p2 = (p2 * 2) % q;
        }
    }
    int shifts[64], ns = 0;
    for (int i = 0; i < q; i++) if (inS[i]) shifts[ns++] = i;
    uint64_t full = (q == 64) ? ~0ULL : ((1ULL << q) - 1);
    int best[65];
    for (int s = 0; s <= q; s++) best[s] = q + 1;
    uint64_t lim = 1ULL << (q - 1);
    for (uint64_t t = 0; t < lim; t++) {
        uint64_t R = (t << 1) | 1ULL;
        uint64_t S = 0;
        for (int k = 0; k < ns; k++) S |= rot(R, shifts[k], q, full);
        int s = __builtin_popcountll(R), m = __builtin_popcountll(S);
        if (m < best[s]) best[s] = m;
    }
    printf("q=%d |S|=%d", q, ns);
    double minsl = 1e9; int arg = 0;
    for (int s = 1; s < q; s++) {
        double r = (double)s / q;
        double c = (-9 * r + sqrt(81 * r * r + 32 * r * (1 - r))) / 16;
        double sl = (double)(best[s] - s) / q - c;
        if (sl < minsl) { minsl = sl; arg = s; }
    }
    printf(" min_slack=%+.4f at s=%d\n   m(s):", minsl, arg);
    for (int s = 1; s < q; s++) printf(" %d:%d", s, best[s]);
    printf("\n");
    return 0;
}
