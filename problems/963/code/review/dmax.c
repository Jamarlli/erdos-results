/* dmax.c -- referee's own checker: largest dissociated subset of a set of positive integers.
 * Reads one set per line (integers separated by spaces/commas), prints "d=<value> witness ...".
 * Depth-first over increasing index sequences; the subset sums of the current set are a bitset;
 * x can be appended iff (S << x) & S == 0.  Branch-and-bound on the size.
 * Optional argument K: only decide whether a dissociated (K)-subset exists (stop at the first).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define W 256            /* 256*64 = 16384 bits: sums up to 16383 */
typedef struct { uint64_t b[W]; } bits;
static long long X[256]; static int n; static int best, bestset[64], cur[64]; static int target = 0;
static long long maxsum;

static int disjoint_shift(const bits *s, long long x) {   /* (s << x) & s == 0 ? */
    int q = (int)(x / 64), r = (int)(x % 64);
    for (int i = W - 1; i >= q; i--) {
        uint64_t v = s->b[i - q] << r;
        if (r && i - q - 1 >= 0) v |= s->b[i - q - 1] >> (64 - r);
        if (v & s->b[i]) return 0;
    }
    return 1;
}
static void or_shift(bits *d, const bits *s, long long x) {
    int q = (int)(x / 64), r = (int)(x % 64);
    *d = *s;
    for (int i = W - 1; i >= q; i--) {
        uint64_t v = s->b[i - q] << r;
        if (r && i - q - 1 >= 0) v |= s->b[i - q - 1] >> (64 - r);
        d->b[i] |= v;
    }
}
static int done = 0;
static void rec(int start, int depth, const bits *s, long long sum) {
    if (done) return;
    if (depth > best) { best = depth; memcpy(bestset, cur, sizeof(int) * depth); if (target && best >= target) { done = 1; return; } }
    for (int i = start; i < n; i++) {
        if (depth + (n - i) <= best) return;
        if (!disjoint_shift(s, X[i])) continue;
        bits t; or_shift(&t, s, X[i]);
        cur[depth] = i;
        rec(i + 1, depth + 1, &t, sum + X[i]);
        if (done) return;
    }
}
static int cmp(const void *a, const void *b) { long long x = *(long long *)a, y = *(long long *)b; return x < y ? -1 : x > y; }
int main(int argc, char **argv) {
    if (argc > 1) target = atoi(argv[1]);
    char line[100000];
    while (fgets(line, sizeof line, stdin)) {
        n = 0; char *p = line;
        while (*p) {
            while (*p && !(*p >= '0' && *p <= '9') && *p != '-') p++;
            if (!*p) break;
            long long v = strtoll(p, &p, 10);
            if (v <= 0) { fprintf(stderr, "non-positive entry\n"); return 1; }
            X[n++] = v;
        }
        if (!n) continue;
        qsort(X, n, sizeof(long long), cmp);
        for (int i = 1; i < n; i++) if (X[i] == X[i - 1]) { fprintf(stderr, "repeated entry\n"); return 1; }
        maxsum = 0; for (int i = 0; i < n; i++) maxsum += X[i];
        if (maxsum >= 64LL * W) { fprintf(stderr, "sum too large (%lld)\n", maxsum); return 1; }
        bits s; memset(&s, 0, sizeof s); s.b[0] = 1;
        best = 0; done = 0;
        rec(0, 0, &s, 0);
        printf("n=%d d%s%d witness", n, (target && done) ? ">=" : "=", best);
        for (int i = 0; i < best; i++) printf(" %lld", X[bestset[i]]);
        printf("\n");
    }
    return 0;
}
