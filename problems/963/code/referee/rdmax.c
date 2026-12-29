/* rdmax.c -- referee tool (written from scratch, shares no code with the project's programs).
 * For each input line (a set of distinct positive integers) print d(X), the size of a largest
 * dissociated subset.  For positive integers, D u {x} (x not in D) is dissociated iff D is and
 * Sigma(D) and Sigma(D)+x are disjoint, where Sigma(D) is the set of subset sums of D.  Sigma is
 * kept as a bitset.  Exhaustive DFS over increasing index sequences with the trivial size bound.
 * Usage: rdmax [target]  -- with target t, prints only whether d >= t (stops at the first witness).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXE 200
static int64_t X[MAXE]; static int nx;
static int W;               /* words per bitset */
static int best, target;
static int wit[MAXE], cur[MAXE];

static int disjoint_shift(const uint64_t *S, int64_t x) {
    /* is S & (S << x) == 0 ? */
    int ws = (int)(x / 64), bs = (int)(x % 64);
    for (int i = W - 1; i >= ws; i--) {
        uint64_t sh = S[i - ws] << bs;
        if (bs && i - ws - 1 >= 0) sh |= S[i - ws - 1] >> (64 - bs);
        if (sh & S[i]) return 0;
    }
    return 1;
}
static void or_shift(uint64_t *dst, const uint64_t *S, int64_t x) {
    int ws = (int)(x / 64), bs = (int)(x % 64);
    for (int i = 0; i < W; i++) dst[i] = S[i];
    for (int i = W - 1; i >= ws; i--) {
        uint64_t sh = S[i - ws] << bs;
        if (bs && i - ws - 1 >= 0) sh |= S[i - ws - 1] >> (64 - bs);
        dst[i] |= sh;
    }
}
static uint64_t *pool;
static void dfs(int start, int size, const uint64_t *S) {
    if (size > best) { best = size; memcpy(wit, cur, sizeof(int) * size); }
    if (target && best >= target) return;
    if (size + (nx - start) <= best) return;
    uint64_t *T = pool + (size_t)(size + 1) * W;
    for (int i = start; i < nx; i++) {
        if (size + (nx - i) <= best) return;
        if (!disjoint_shift(S, X[i])) continue;
        or_shift(T, S, X[i]);
        cur[size] = (int)X[i];
        dfs(i + 1, size + 1, T);
        if (target && best >= target) return;
    }
}
int main(int argc, char **argv) {
    target = argc > 1 ? atoi(argv[1]) : 0;
    char line[1 << 16];
    while (fgets(line, sizeof line, stdin)) {
        nx = 0; char *p = line;
        while (*p) {
            while (*p && (*p < '0' || *p > '9')) p++;
            if (!*p) break;
            X[nx++] = strtoll(p, &p, 10);
        }
        if (nx == 0) continue;
        int64_t sum = 0;
        for (int i = 0; i < nx; i++) { if (X[i] <= 0) { fprintf(stderr, "nonpositive\n"); return 1; } sum += X[i]; }
        for (int i = 0; i < nx; i++) for (int j = i + 1; j < nx; j++) if (X[i] == X[j]) { fprintf(stderr, "repeated\n"); return 1; }
        W = (int)(sum / 64) + 2;
        pool = calloc((size_t)(nx + 2) * W, sizeof(uint64_t));
        pool[0] = 1;                 /* Sigma(empty) = {0} */
        best = 0;
        dfs(0, 0, pool);
        if (target) printf("n=%d d>=%d: %s", nx, target, best >= target ? "YES witness" : "NO");
        else printf("n=%d d=%d witness", nx, best);
        if (!target || best >= target) for (int i = 0; i < best; i++) printf(" %d", wit[i]);
        printf("\n");
        free(pool);
    }
    return 0;
}
