/* Search for regular voltage lifts (regular covers) whose line graph has diameter <= t.
 * Base: k vertices, d-regular multigraph with ordinary edges, loops and semi-edges.
 * Voltage group: given by multiplication table (TABLE.grp: int32 m, m*m int32).
 * Lift vertex (v,g), dart v->w with voltage a gives edge (v,g) ~ (w, g*a).
 * Usage: liftsearch TABLE.grp k d t seconds seed [maxsemi]
 * Prints FOUND lines: "FOUND N=<k*m> k m d t | type v w a ; ..." with group element indices.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static int m, k, d, t, R, N;
static int *T, *inv, eid;
static int *invols, ni;
static unsigned long long rs;
static unsigned long long rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }

#define MAXE 256
typedef struct { int type, v, w, a; } Edge; /* type 0 ordinary, 1 loop, 2 semi */
static Edge E[MAXE]; static int ne;
static int dv[64][32], da[64][32]; /* darts: target vertex, voltage */
static int *dist, *q;

static void build_darts(void) {
    int cnt[64]; memset(cnt, 0, sizeof cnt);
    for (int i = 0; i < ne; i++) {
        Edge *e = &E[i];
        if (e->type == 0) { dv[e->v][cnt[e->v]] = e->w; da[e->v][cnt[e->v]++] = e->a; dv[e->w][cnt[e->w]] = e->v; da[e->w][cnt[e->w]++] = inv[e->a]; }
        else if (e->type == 1) { dv[e->v][cnt[e->v]] = e->v; da[e->v][cnt[e->v]++] = e->a; dv[e->v][cnt[e->v]] = e->v; da[e->v][cnt[e->v]++] = inv[e->a]; }
        else { dv[e->v][cnt[e->v]] = e->v; da[e->v][cnt[e->v]++] = e->a; }
    }
}

static int simple(void) {
    for (int v = 0; v < k; v++)
        for (int i = 0; i < d; i++) {
            if (dv[v][i] == v && da[v][i] == eid) return 0;
            for (int j = 0; j < i; j++) if (dv[v][i] == dv[v][j] && da[v][i] == da[v][j]) return 0;
        }
    return 1;
}

static long score(long cap) {
    long bad = 0;
    for (int i = 0; i < ne; i++) {
        for (int x = 0; x < N; x++) dist[x] = -1;
        int qh = 0, qt = 0;
        int s0 = E[i].v * m + eid;
        int s1 = (E[i].type == 0 ? E[i].w : E[i].v) * m + E[i].a;
        dist[s0] = 0; q[qt++] = s0;
        if (dist[s1] < 0) { dist[s1] = 0; q[qt++] = s1; }
        while (qh < qt) {
            int x = q[qh++];
            if (dist[x] >= R) continue;
            int v = x / m, g = x % m;
            for (int j = 0; j < d; j++) {
                int y = dv[v][j] * m + T[g * m + da[v][j]];
                if (dist[y] < 0) { dist[y] = dist[x] + 1; q[qt++] = y; }
            }
        }
        for (int x = 0; x < N; x++) if (dist[x] < 0) {
            int v = x / m, g = x % m;
            for (int j = 0; j < d; j++) { int y = dv[v][j] * m + T[g * m + da[v][j]]; if (dist[y] < 0) bad++; }
        }
        if (bad > cap) return bad;
    }
    return bad;
}

static int randvolt(int type) {
    if (type == 2) return invols[rnd() % ni];
    for (;;) { int a = rnd() % m; if (type == 1 && (a == eid || inv[a] == a)) continue; return a; }
}

/* random base: configuration model with semi-edges */
static int random_base(int maxsemi) {
    int stubs[2048], ns = 0;
    ne = 0;
    for (int v = 0; v < k; v++) {
        int s = (ni > 0 && maxsemi > 0) ? (int)(rnd() % (maxsemi + 1)) : 0;
        for (int j = 0; j < s; j++) { E[ne].type = 2; E[ne].v = v; E[ne].w = v; ne++; }
        for (int j = s; j < d; j++) stubs[ns++] = v;
    }
    if (ns % 2) return 0;
    for (int i = ns - 1; i > 0; i--) { int j = rnd() % (i + 1); int tmp = stubs[i]; stubs[i] = stubs[j]; stubs[j] = tmp; }
    for (int i = 0; i < ns; i += 2) {
        int a = stubs[i], b = stubs[i + 1];
        if (a == b) { E[ne].type = 1; E[ne].v = a; E[ne].w = a; }
        else { E[ne].type = 0; E[ne].v = a; E[ne].w = b; }
        ne++;
    }
    /* connectivity of base */
    int comp[64]; for (int v = 0; v < k; v++) comp[v] = v;
    for (int it = 0; it < k; it++) for (int i = 0; i < ne; i++) { int a = comp[E[i].v], b = comp[E[i].w]; int mn = a < b ? a : b; comp[E[i].v] = comp[E[i].w] = mn; }
    for (int it = 0; it < k; it++) for (int i = 0; i < ne; i++) { int a = comp[E[i].v], b = comp[E[i].w]; int mn = a < b ? a : b; comp[E[i].v] = comp[E[i].w] = mn; }
    for (int v = 0; v < k; v++) if (comp[v] != 0) return 0;
    if (m == 1) return 0;
    for (int i = 0; i < ne; i++) { if (E[i].type == 1 && m <= 2) return 0; E[i].a = randvolt(E[i].type); }
    return 1;
}

int main(int argc, char **argv) {
    if (argc < 7) { fprintf(stderr, "usage\n"); return 2; }
    FILE *f = fopen(argv[1], "rb");
    if (!f || fread(&m, 4, 1, f) != 1) return 2;
    T = malloc(sizeof(int) * (size_t)m * m);
    if (fread(T, 4, (size_t)m * m, f) != (size_t)m * m) return 2;
    fclose(f);
    k = atoi(argv[2]); d = atoi(argv[3]); t = atoi(argv[4]); R = t - 1;
    double secs = atof(argv[5]);
    rs = 88172645463325252ULL ^ ((unsigned long long)atoll(argv[6]) + 1) * 0x9E3779B97F4A7C15ULL;
    int maxsemi = argc > 7 ? atoi(argv[7]) : 1;
    double per = argc > 8 ? atof(argv[8]) : 5.0, T0 = argc > 9 ? atof(argv[9]) : 2.0, cool = argc > 10 ? atof(argv[10]) : 0.999;
    N = k * m;
    inv = malloc(sizeof(int) * m); invols = malloc(sizeof(int) * m);
    dist = malloc(sizeof(int) * N); q = malloc(sizeof(int) * N);
    eid = -1; for (int x = 0; x < m; x++) if (T[x * m + x] == x) { eid = x; break; }
    for (int x = 0; x < m; x++) for (int y = 0; y < m; y++) if (T[x * m + y] == eid) { inv[x] = y; break; }
    ni = 0; for (int x = 0; x < m; x++) if (x != eid && inv[x] == x) invols[ni++] = x;
    clock_t c0 = clock(); long best = 1L << 60; int found = 0;
    while ((double)(clock() - c0) / CLOCKS_PER_SEC < secs && !found) {
        if (!random_base(maxsemi)) continue;
        build_darts();
        int tries = 0; while (!simple() && tries < 1000) { int i = rnd() % ne; E[i].a = randvolt(E[i].type); build_darts(); tries++; }
        if (!simple()) continue;
        long sc = score(1L << 60); long bsc = sc;
        double temp = T0; long steps = 0;
        clock_t cr = clock();
        while (sc > 0 && (double)(clock() - cr) / CLOCKS_PER_SEC < per) {
            int i = rnd() % ne; int old = E[i].a;
            E[i].a = randvolt(E[i].type); build_darts();
            if (!simple()) { E[i].a = old; build_darts(); continue; }
            double lim = sc + (temp > 0 ? -temp * __builtin_log(((rnd() >> 11) + 1.0) / 9007199254740993.0) : 0);
            long s2 = score((long)lim);
            if (s2 <= lim) { sc = s2; if (sc < bsc) bsc = sc; }
            else { E[i].a = old; build_darts(); }
            steps++;
            if ((steps & 255) == 0) temp *= cool;
        }
        if (bsc < best) best = bsc;
        if (sc == 0) {
            printf("FOUND N=%d k=%d m=%d d=%d t=%d |", N, k, m, d, t);
            for (int i = 0; i < ne; i++) printf(" %d %d %d %d ;", E[i].type, E[i].v, E[i].w, E[i].a);
            printf("\n"); fflush(stdout); found = 1;
        }
    }
    printf("BEST %ld\n", best);
    return 0;
}
