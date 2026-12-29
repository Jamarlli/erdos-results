/* Simulated annealing for Cayley graphs Cay(G,S), |S| = d (S = S^-1, 1 not in S),
 * whose line graph has diameter <= t: for every two edges some ends are at distance <= t-1.
 * Usage: t5anneal TABLE.grp d t seconds seed [T0]
 * TABLE.grp: int32 n, then n*n int32 multiplication table (g*h at g*n+h).
 * Score = sum over generators s (one per inverse pair) of the number of darts (x, x*s')
 * with both ends at distance >= t from the edge {1, s}.  Score 0 <=> line-diameter <= t
 * (by vertex-transitivity every edge is a translate of some {1, s}).
 * Prints "FOUND n d t : s1 ... sd" and exits on success, else "BEST score".
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>

static int n, d, t, R, eid;
static int *T, *inv, *dist, *q;
static unsigned long long rs;
static unsigned long long rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static double urand(void) { return (rnd() >> 11) * (1.0 / 9007199254740992.0); }

static long score(const int *S) {
    long bad = 0;
    for (int i = 0; i < d; i++) {
        int s = S[i], skip = 0;
        for (int j = 0; j < i; j++) if (S[j] == inv[s]) skip = 1;
        if (skip) continue;
        for (int v = 0; v < n; v++) dist[v] = -1;
        int qh = 0, qt = 0;
        dist[eid] = 0; q[qt++] = eid;
        dist[s] = 0; q[qt++] = s;
        while (qh < qt) {
            int x = q[qh++];
            if (dist[x] >= R) continue;
            for (int k = 0; k < d; k++) {
                int y = T[(size_t)x * n + S[k]];
                if (dist[y] < 0) { dist[y] = dist[x] + 1; q[qt++] = y; }
            }
        }
        for (int x = 0; x < n; x++) if (dist[x] < 0)
            for (int k = 0; k < d; k++) if (dist[T[(size_t)x * n + S[k]]] < 0) bad++;
    }
    return bad;
}

static int valid(const int *S) {
    for (int i = 0; i < d; i++) {
        if (S[i] == eid) return 0;
        for (int j = 0; j < i; j++) if (S[i] == S[j]) return 0;
    }
    return 1;
}

static int *invols, ni, *others, no;

/* S layout: first ninv involutions, then pairs (s, s^-1) */
static void randset(int *S, int ninv) {
    do {
        for (int i = 0; i < ninv; i++) S[i] = invols[rnd() % ni];
        for (int i = 0; i < (d - ninv) / 2; i++) { int s = others[rnd() % no]; S[ninv + 2 * i] = s; S[ninv + 2 * i + 1] = inv[s]; }
    } while (!valid(S));
}

int main(int argc, char **argv) {
    if (argc < 6) { fprintf(stderr, "usage\n"); return 2; }
    FILE *f = fopen(argv[1], "rb");
    if (!f || fread(&n, 4, 1, f) != 1) return 2;
    T = malloc(sizeof(int) * (size_t)n * n);
    if (fread(T, 4, (size_t)n * n, f) != (size_t)n * n) return 2;
    fclose(f);
    d = atoi(argv[2]); t = atoi(argv[3]); R = t - 1;
    double secs = atof(argv[4]);
    rs = 0x9E3779B97F4A7C15ULL * (unsigned long long)(atoll(argv[5]) + 1);
    double T0 = argc > 6 ? atof(argv[6]) : 3.0;
    inv = malloc(sizeof(int) * n); dist = malloc(sizeof(int) * n); q = malloc(sizeof(int) * n);
    eid = -1;
    for (int x = 0; x < n; x++) if (T[(size_t)x * n + x] == x) { eid = x; break; }
    for (int x = 0; x < n; x++) for (int y = 0; y < n; y++) if (T[(size_t)x * n + y] == eid) { inv[x] = y; break; }
    invols = malloc(sizeof(int) * n); others = malloc(sizeof(int) * n); ni = no = 0;
    for (int x = 0; x < n; x++) { if (x == eid) continue; if (inv[x] == x) invols[ni++] = x; else others[no++] = x; }
    int opts[64], nopt = 0;
    for (int i = d % 2; i <= d && i <= ni; i += 2) if ((d - i) / 2 <= no / 2) opts[nopt++] = i;
    if (!nopt) { printf("NOSET\n"); return 0; }
    long best = 1L << 60;
    clock_t c0 = clock();
    int cur[64], nw[64];
    while ((double)(clock() - c0) / CLOCKS_PER_SEC < secs) {
        int ninv = opts[rnd() % nopt];
        randset(cur, ninv);
        long sc = score(cur);
        long it = 0, iters = 3000;
        for (it = 0; it < iters && sc > 0; it++) {
            double temp = T0 * (1.0 - (double)it / iters) + 1e-9;
            memcpy(nw, cur, sizeof(int) * d);
            int nslots = ninv + (d - ninv) / 2;
            int sl = rnd() % nslots;
            if (sl < ninv) nw[sl] = invols[rnd() % ni];
            else { int i = sl - ninv; int s = others[rnd() % no]; nw[ninv + 2 * i] = s; nw[ninv + 2 * i + 1] = inv[s]; }
            if (!valid(nw)) continue;
            long s2 = score(nw);
            if (s2 <= sc || urand() < exp(-(double)(s2 - sc) / (temp * (1 + sc / 50.0)))) { memcpy(cur, nw, sizeof(int) * d); sc = s2; }
            if (sc < best) best = sc;
        }
        if (sc < best) best = sc;
        if (sc == 0) {
            printf("FOUND %d %d %d :", n, d, t);
            for (int i = 0; i < d; i++) printf(" %d", cur[i]);
            printf("\n");
            fflush(stdout);
            return 0;
        }
        if ((double)(clock() - c0) / CLOCKS_PER_SEC >= secs) break;
    }
    printf("BEST %ld\n", best);
    return 0;
}
