/* window.c -- exhaustive branch and bound:
 * largest subset S of a candidate list (all integers in [1,N], or the odd ones)
 * with d(S) <= K, i.e. no dissociated (K+1)-subset.
 * Usage: window K N mode [printall]   mode: a = all integers, o = odd only
 * Prints the maximum size and (with printall=1) every maximum set.
 * Exact integer arithmetic; subset sums kept as bitsets.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXW 80            /* words per bitset: sums up to 64*MAXW-1 */
typedef struct { uint64_t w[MAXW]; } bs_t;

static int K, N, NW, printall;
static int cand[4096], m;
static int cur[256], cs;
static int best = 0; static int npre = 0, pre[256];
static long long nbest = 0, nodes = 0;

/* lists of dissociated j-subsets (as sum bitsets), j = 0..K */
static bs_t *L[16];
static int cnt[16], cap[16];

static void shl(const bs_t *a, int s, bs_t *r) {
    int ws = s >> 6, bsh = s & 63;
    for (int i = NW - 1; i >= 0; i--) {
        uint64_t v = 0;
        int j = i - ws;
        if (j >= 0) {
            v = a->w[j] << bsh;
            if (bsh && j - 1 >= 0) v |= a->w[j - 1] >> (64 - bsh);
        }
        r->w[i] = v;
    }
}
static int disjoint_shift(const bs_t *a, int s) { /* a & (a<<s) == 0 ? */
    bs_t t; shl(a, s, &t);
    for (int i = 0; i < NW; i++) if (a->w[i] & t.w[i]) return 0;
    return 1;
}
static void push(int j, const bs_t *b) {
    if (cnt[j] == cap[j]) {
        cap[j] = cap[j] ? 2 * cap[j] : 1024;
        L[j] = realloc(L[j], sizeof(bs_t) * (size_t)cap[j]);
        if (!L[j]) { fprintf(stderr, "oom\n"); exit(1); }
    }
    L[j][cnt[j]++] = *b;
}

static void dfs(int idx) {
    nodes++;
    if (cs > best || (cs == best && printall && cs > 0)) {
        if (cs > best) { best = cs; nbest = 0; }
        nbest++;
        if (printall || nbest == 1) {
            printf("size %d:", cs);
            for (int i = 0; i < cs; i++) printf(" %d", cur[i]);
            printf("\n"); fflush(stdout);
        }
    }
    for (int t = idx; t < m; t++) {
        if (cs + (m - t) < best + (printall ? 0 : 1)) return; /* bound */
        int y = cand[t];
        /* every dissociated K-subset must become dependent */
        int ok = 1;
        for (int i = 0; i < cnt[K] && ok; i++) if (disjoint_shift(&L[K][i], y)) ok = 0;
        if (!ok) continue;
        int saved[16];
        for (int j = 0; j <= K; j++) saved[j] = cnt[j];
        for (int j = K - 1; j >= 0; j--) {
            int c = saved[j];
            for (int i = 0; i < c; i++) {
                if (disjoint_shift(&L[j][i], y)) {
                    bs_t nb, sh; shl(&L[j][i], y, &sh);
                    for (int q = 0; q < NW; q++) nb.w[q] = L[j][i].w[q] | sh.w[q];
                    push(j + 1, &nb);
                }
            }
        }
        cur[cs++] = y;
        dfs(t + 1);
        cs--;
        for (int j = 0; j <= K; j++) cnt[j] = saved[j];
    }
}

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: window_pre K N a|o|e prelist [printall]\n"); return 1; }
    K = atoi(argv[1]); N = atoi(argv[2]);
    char mode = argv[3][0];
    { const char *q = argv[4]; while (*q) { pre[npre++] = atoi(q); while (*q && *q != ',') q++; if (*q == ',') q++; } }
    printall = argc > 5 ? atoi(argv[5]) : 0;
    int mx = N; for (int i = 0; i < npre; i++) if (pre[i] > mx) mx = pre[i];
    int maxsum = (K + 1) * mx + 1;
    NW = maxsum / 64 + 2;
    if (NW > MAXW) { fprintf(stderr, "N too large\n"); return 1; }
    m = 0;
    for (int x = 1; x <= N; x++) {
        int inpre = 0; for (int i = 0; i < npre; i++) if (pre[i] == x) inpre = 1;
        if (inpre) continue;
        if (mode == 'a' || (mode == 'o' && (x & 1)) || (mode == 'e' && x % 8 == 1)) cand[m++] = x;
    }
    bs_t z; memset(&z, 0, sizeof z); z.w[0] = 1;
    push(0, &z);
    /* insert the pre-elements one by one (must keep d <= K) */
    for (int p = 0; p < npre; p++) {
        int y = pre[p];
        for (int i = 0; i < cnt[K]; i++) if (disjoint_shift(&L[K][i], y)) { printf("prelist already has d > K\n"); return 0; }
        int saved[16]; for (int j = 0; j <= K; j++) saved[j] = cnt[j];
        for (int j = K - 1; j >= 0; j--) for (int i = 0; i < saved[j]; i++) if (disjoint_shift(&L[j][i], y)) {
            bs_t nb, sh; shl(&L[j][i], y, &sh); for (int q = 0; q < NW; q++) nb.w[q] = L[j][i].w[q] | sh.w[q]; push(j + 1, &nb); }
        cur[cs++] = y;
    }
    int base = cs;
    dfs(0);
    printf("K=%d N=%d mode=%c pre=%d max=%d (extra %d) count=%lld nodes=%lld\n", K, N, mode, npre, best, best - base, nbest, nodes);
    return 0;
}
