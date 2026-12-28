/* Referee: l_A(t) = least number of elements of A summing to t, by plain DP (no BFS),
   and the level densities #{t<=N : l(t)=k}/N at checkpoints.
   Usage: ref_wordlen SET NMAX   (SET: smooth23 | pow2 | pow2or3) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int main(int argc, char **argv) {
    const char *set = argv[1];
    long NMAX = atol(argv[2]);
    long A[4096]; int nA = 0;
    for (long p = 1; p <= NMAX; p *= 2)
        for (long v = p; v <= NMAX; v *= 3) {
            int isp2 = (v == p), isp3 = (p == 1);
            if (!strcmp(set, "smooth23") || (!strcmp(set, "pow2") && isp2) ||
                (!strcmp(set, "pow2or3") && (isp2 || isp3)))
                A[nA++] = v;
        }
    /* sort A */
    for (int i = 0; i < nA; i++) for (int j = i + 1; j < nA; j++) if (A[j] < A[i]) { long t = A[i]; A[i] = A[j]; A[j] = t; }
    unsigned char *L = malloc(NMAX + 1);
    L[0] = 0;
    long cnt[64] = {0};
    long checkpoints[] = {10, 30, 100, 300, 1000, 3000, 10000, 30000, 100000, 300000, 1000000, 3000000};
    int ci = 0;
    for (long t = 1; t <= NMAX; t++) {
        int best = 255;
        for (int i = 0; i < nA && A[i] <= t; i++) {
            int v = L[t - A[i]] + 1;
            if (v < best) best = v;
        }
        L[t] = best; cnt[best]++;
        if (ci < 12 && t == checkpoints[ci]) {
            int argk = 0; long mx = 0, h = 0;
            printf("%s N=%ld :", set, t);
            for (int k = 1; k < 64; k++) if (cnt[k]) { printf(" %d:%.4f", k, (double)cnt[k] / t); if (cnt[k] > mx) { mx = cnt[k]; argk = k; } h = k; }
            printf(" | maxlen=%ld top level %d dens=%.4f\n", h, argk, (double)mx / t);
            ci++;
        }
    }
    return 0;
}
