/* rsearch.c -- referee's own exhaustive search (written from scratch; no code taken from
 * ordsearch*.c or indep*.c).
 *
 * Question: are there reals 0 < x_1 < ... < x_n (all odd integers in mode o) with no
 * dissociated (k+1)-subset?  Gap coordinates g_1 = x_1, g_j = x_j - x_{j-1}: the domain is the
 * open orthant g > 0.  A relation sum c_i x_i is the linear form c'_j = sum_{i>=j} c_i in g.
 * Relations whose c' has one sign are nonzero on the open orthant and are discarded.
 *
 * Node = flat L (relations imposed on the path) + excluded relations.  Region = points of
 * (open orthant) n L (odd points in mode o) where no excluded relation vanishes.  Extreme rays
 * of the closed cone {g >= 0} n L are maintained exactly by double description (combinatorial
 * adjacency test with a cardinality pre-filter).  Branch on an uncovered (k+1)-subset T: every
 * region point makes T dependent through a relation of T that is viable (takes both signs on
 * the rays) and not excluded; child i imposes r_i = 0 and excludes r_1..r_{i-1}.
 * Odd test (mode o): x odd <=> g = e_1 + 2h, h integer; A h = -A e_1 / 2 solved over Z by a
 * Smith-type diagonalisation (row operations carried to the right-hand side, column operations
 * on A only).
 * Subset order: decreasing sum of indices, ties by decreasing bitmask (different from both
 * project programs).  Branching subset: first uncovered one with <= 1 viable non-excluded
 * relation, else the one with fewest.
 *
 * Usage: rsearch n k o|a     env: BUDGET=sec RESUME=path GUIDE=x1,..,xn QUIET=1
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

#define MAXN 20
#define MAXD 32
typedef __int128 i128;

static int n, k, odd;
static int nrel; static int8_t *rc;      /* nrel x n gap-coordinate coefficients */
static uint32_t *rmask; static int8_t *rsg; /* x-coordinate signs, nrel x n */
static int *mstart, *mcount;              /* relations by support mask */
static int nsub; static uint32_t *smask; static int *slist_start, *slist;

static long long nodes, leaves, d_odd, d_excl, d_sub;
static int8_t *st[MAXD + 1]; static uint8_t *cov[MAXD + 1];
static uint8_t *forb; static int forbl[1 << 17], nforb;
static int path[MAXD], plen;
static int guided; static int64_t gx[MAXN];
static double budget, t0w; static int stopped, stoplen, stoppath[MAXD], idx[MAXD];
static int resuming, rlen, rpath[MAXD];
static int quiet; static long long stopnodes;

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }

typedef struct { int t; int64_t *v; } Rays;

static int ok_support(int s) { if (s < 3 || s > k + 1) return 0; if (odd && (s & 1)) return 0; return 1; }

static int popc(uint32_t x) { return __builtin_popcount(x); }

static void build(void) {
    int cap = 4096; nrel = 0;
    rc = malloc((size_t)cap * n); rsg = malloc((size_t)cap * n); rmask = malloc(sizeof(uint32_t) * cap);
    mstart = calloc((size_t)1 << n, sizeof(int)); mcount = calloc((size_t)1 << n, sizeof(int));
    for (uint32_t U = 1; U < (1u << n); U++) {
        int s = popc(U);
        if (!ok_support(s)) continue;
        int ids[MAXN], m = 0;
        for (int i = 0; i < n; i++) if (U >> i & 1) ids[m++] = i;
        mstart[U] = nrel;
        for (int pat = 0; pat < (1 << (s - 1)); pat++) {
            int8_t c[MAXN] = {0};
            c[ids[0]] = 1;
            for (int q = 1; q < s; q++) c[ids[q]] = (pat >> (q - 1) & 1) ? -1 : 1;
            int8_t g[MAXN]; int acc = 0, pos = 0, neg = 0;
            for (int j = n - 1; j >= 0; j--) { acc += c[j]; g[j] = (int8_t)acc; if (acc > 0) pos = 1; if (acc < 0) neg = 1; }
            if (!(pos && neg)) continue;
            if (nrel == cap) { cap *= 2; rc = realloc(rc, (size_t)cap * n); rsg = realloc(rsg, (size_t)cap * n); rmask = realloc(rmask, sizeof(uint32_t) * cap); }
            memcpy(rc + (size_t)nrel * n, g, n); memcpy(rsg + (size_t)nrel * n, c, n); rmask[nrel] = U; nrel++;
        }
        mcount[U] = nrel - mstart[U];
    }
    /* (k+1)-subsets */
    int m = k + 1, cap2 = 1024; nsub = 0; smask = malloc(sizeof(uint32_t) * cap2);
    for (uint32_t U = 0; U < (1u << n); U++) if (popc(U) == m) { if (nsub == cap2) { cap2 *= 2; smask = realloc(smask, sizeof(uint32_t) * cap2); } smask[nsub++] = U; }
    /* sort: decreasing index sum, ties decreasing mask */
    for (int i = 1; i < nsub; i++) {
        uint32_t x = smask[i]; int j = i - 1;
        int sx = 0; for (int q = 0; q < n; q++) if (x >> q & 1) sx += q;
        while (j >= 0) {
            int sy = 0; for (int q = 0; q < n; q++) if (smask[j] >> q & 1) sy += q;
            if (sy > sx || (sy == sx && smask[j] > x)) break;
            smask[j + 1] = smask[j]; j--;
        }
        smask[j + 1] = x;
    }
    slist_start = malloc(sizeof(int) * (nsub + 1));
    long long tot = 0;
    for (int s = 0; s < nsub; s++) { uint32_t T = smask[s]; for (uint32_t U = T; U; U = (U - 1) & T) tot += mcount[U]; }
    slist = malloc(sizeof(int) * tot); tot = 0;
    for (int s = 0; s < nsub; s++) {
        slist_start[s] = (int)tot; uint32_t T = smask[s];
        for (uint32_t U = T; U; U = (U - 1) & T) for (int r = mstart[U]; r < mstart[U] + mcount[U]; r++) slist[tot++] = r;
    }
    slist_start[nsub] = (int)tot;
}

static inline int64_t val(int r, const int64_t *v) { const int8_t *c = rc + (size_t)r * n; int64_t s = 0; for (int j = 0; j < n; j++) s += c[j] * v[j]; return s; }

static int64_t g64(int64_t a, int64_t b) { if (a < 0) a = -a; if (b < 0) b = -b; while (b) { int64_t t = a % b; a = b; b = t; } return a; }

static Rays cut(const Rays *R, int r, int dim) {
    int t = R->t; int64_t *vv = malloc(sizeof(int64_t) * t); uint32_t *Z = malloc(sizeof(uint32_t) * t);
    for (int p = 0; p < t; p++) {
        vv[p] = val(r, R->v + (size_t)p * n);
        uint32_t z = 0; for (int j = 0; j < n; j++) if (R->v[(size_t)p * n + j] == 0) z |= 1u << j;
        Z[p] = z;
    }
    Rays o; int cap = t * t + 4; o.v = malloc(sizeof(int64_t) * (size_t)cap * n); o.t = 0;
    for (int p = 0; p < t; p++) if (vv[p] == 0) { memcpy(o.v + (size_t)o.t * n, R->v + (size_t)p * n, sizeof(int64_t) * n); o.t++; }
    for (int p = 0; p < t; p++) if (vv[p] > 0) for (int q = 0; q < t; q++) if (vv[q] < 0) {
        uint32_t zz = Z[p] & Z[q];
        if (popc(zz) < dim - 2) continue;                /* necessary for adjacency */
        int adj = 1;
        for (int u = 0; u < t && adj; u++) if (u != p && u != q && (Z[u] & zz) == zz) adj = 0;
        if (!adj) continue;
        i128 w[MAXN]; int64_t g = 0;
        for (int j = 0; j < n; j++) {
            w[j] = (i128)vv[p] * R->v[(size_t)q * n + j] - (i128)vv[q] * R->v[(size_t)p * n + j];
            if (w[j] < 0) { fprintf(stderr, "negative ray entry\n"); exit(4); }
            if (w[j] > ((i128)1 << 62)) { fprintf(stderr, "ray overflow\n"); exit(4); }
        }
        for (int j = 0; j < n; j++) g = g64(g, (int64_t)w[j]);
        for (int j = 0; j < n; j++) o.v[(size_t)o.t * n + j] = (int64_t)w[j] / g;
        o.t++;
    }
    free(vv); free(Z);
    return o;
}
static int interior(const Rays *R) {
    for (int j = 0; j < n; j++) { int okj = 0; for (int p = 0; p < R->t; p++) if (R->v[(size_t)p * n + j] > 0) { okj = 1; break; } if (!okj) return 0; }
    return 1;
}

/* status: -1 unknown, 0 vanishes on L, 1 viable, 2 one-signed nonzero, 3 one-signed or zero */
static int status(const Rays *R, int d, int r) {
    int s = st[d][r];
    if (s == 0 || s == 1 || s == 2) return s;
    int pos = 0, neg = 0;
    for (int p = 0; p < R->t; p++) { int64_t x = val(r, R->v + (size_t)p * n); if (x > 0) pos = 1; else if (x < 0) neg = 1; if (pos && neg) break; }
    if (s == 3 && pos && neg) { fprintf(stderr, "inheritance violated\n"); exit(6); }
    s = (pos && neg) ? 1 : (pos || neg) ? 2 : 0;
    st[d][r] = (int8_t)s; return s;
}

/* odd test */
#define BIG ((int64_t)1 << 40)
static int odd_ok(void) {
    int m = plen; if (m == 0) return 1;
    int64_t A[MAXD][MAXN], b[MAXD];
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < n; j++) A[i][j] = rc[(size_t)path[i] * n + j];
        if (A[i][0] % 2) { fprintf(stderr, "odd first coefficient\n"); exit(7); }
        b[i] = -A[i][0] / 2;
    }
    int r = 0;
    while (r < m && r < n) {
        int bi = -1, bj = -1; int64_t bv = 0;
        for (int i = r; i < m; i++) for (int j = r; j < n; j++) if (A[i][j] && (bi < 0 || llabs(A[i][j]) < bv)) { bi = i; bj = j; bv = llabs(A[i][j]); }
        if (bi < 0) break;
        for (;;) {
            if (bi != r) { for (int j = 0; j < n; j++) { int64_t t = A[r][j]; A[r][j] = A[bi][j]; A[bi][j] = t; } int64_t t = b[r]; b[r] = b[bi]; b[bi] = t; }
            if (bj != r) { for (int i = 0; i < m; i++) { int64_t t = A[i][r]; A[i][r] = A[i][bj]; A[i][bj] = t; } }
            int64_t p = A[r][r];
            for (int i = r + 1; i < m; i++) if (A[i][r]) {
                int64_t q = A[i][r] / p;
                for (int j = 0; j < n; j++) { A[i][j] -= q * A[r][j]; if (llabs(A[i][j]) > BIG) { fprintf(stderr, "odd overflow\n"); exit(7); } }
                b[i] -= q * b[r]; if (llabs(b[i]) > BIG) { fprintf(stderr, "odd overflow b\n"); exit(7); }
            }
            for (int j = r + 1; j < n; j++) if (A[r][j]) {
                int64_t q = A[r][j] / p;
                for (int i = 0; i < m; i++) { A[i][j] -= q * A[i][r]; if (llabs(A[i][j]) > BIG) { fprintf(stderr, "odd overflow\n"); exit(7); } }
            }
            bi = -1; bj = -1; bv = 0;
            for (int i = r + 1; i < m; i++) if (A[i][r] && (bi < 0 || llabs(A[i][r]) < bv)) { bi = i; bj = r; bv = llabs(A[i][r]); }
            for (int j = r + 1; j < n; j++) if (A[r][j] && (bi < 0 || llabs(A[r][j]) < bv)) { bi = r; bj = j; bv = llabs(A[r][j]); }
            if (bi < 0) break;
        }
        r++;
    }
    for (int i = 0; i < r; i++) if (b[i] % A[i][i]) return 0;
    for (int i = r; i < m; i++) if (b[i]) return 0;
    return 1;
}

static int gvan(int r) { int64_t s = 0; for (int i = 0; i < n; i++) s += rsg[(size_t)r * n + i] * gx[i]; return s == 0; }

static void leaf(const Rays *R) {
    leaves++;
    int64_t p[MAXN] = {0}, x[MAXN];
    for (int q = 0; q < R->t; q++) for (int j = 0; j < n; j++) p[j] += R->v[(size_t)q * n + j];
    int64_t a = 0; for (int j = 0; j < n; j++) { a += p[j]; x[j] = a; }
    printf("LEAF dim %d interior", n - plen);
    for (int j = 0; j < n; j++) printf("%s%lld", j ? "," : " ", (long long)x[j]);
    printf(" eqs");
    for (int i = 0; i < plen; i++) { printf(" ["); int f = 1; for (int j = 0; j < n; j++) { int s = rsg[(size_t)path[i] * n + j]; if (s) { printf("%s%c%d", f ? "" : " ", s > 0 ? '+' : '-', j + 1); f = 0; } } printf("]"); }
    printf("\n"); fflush(stdout);
}

static void search(const Rays *R, int d) {
    if (stopped) return;
    if (!resuming && ((budget > 0 && (nodes & 31) == 0 && now() - t0w > budget) || (stopnodes > 0 && nodes >= stopnodes))) { stopped = 1; stoplen = d; memcpy(stoppath, idx, sizeof(int) * d); return; }
    if (resuming && d == rlen) resuming = 0;
    nodes++;
    if (!quiet && (nodes % 100000) == 0) fprintf(stderr, "nodes %lld leaves %lld depth %d rays %d\n", nodes, leaves, d, R->t);
    if (odd && !odd_ok()) { d_odd++; if (guided) printf("GUIDE dies: odd test depth %d\n", d); return; }
    for (int i = 0; i < nforb; i++) if (status(R, d, forbl[i]) == 0) { d_excl++; if (guided) printf("GUIDE dies: excluded vanishes depth %d\n", d); return; }
    int best = -1, bc = 1 << 30;
    for (int s = 0; s < nsub; s++) {
        if (cov[d][s]) continue;
        int c = 0, covered = 0;
        for (int q = slist_start[s]; q < slist_start[s + 1]; q++) {
            int r = slist[q], x = status(R, d, r);
            if (x == 0) { covered = 1; break; }
            if (x == 1 && !forb[r]) c++;
        }
        if (covered) { cov[d][s] = 1; continue; }
        if (c < bc) { bc = c; best = s; if (c <= 1) break; }
    }
    if (best < 0) { leaf(R); if (guided) printf("GUIDE reaches a leaf depth %d\n", d); return; }
    if (bc == 0) { d_sub++; if (guided) printf("GUIDE dies: dead subset depth %d\n", d); return; }
    int ch[1024], nch = 0;
    for (int q = slist_start[best]; q < slist_start[best + 1]; q++) { int r = slist[q]; if (st[d][r] == 1 && !forb[r]) ch[nch++] = r; }
    int lo = 0, hi = nch;
    if (guided) { int g = -1; for (int i = 0; i < nch; i++) if (gvan(ch[i])) { g = i; break; } if (g < 0) { printf("GUIDE dies: no child depth %d\n", d); return; } lo = g; hi = g + 1; }
    if (resuming) { if (rpath[d] >= nch) { fprintf(stderr, "bad resume\n"); exit(3); } lo = rpath[d]; }
    if (d == 0 && !quiet) fprintf(stderr, "root children %d\n", nch);
    int nf0 = nforb;
    for (int i = 0; i < lo; i++) { forb[ch[i]] = 1; forbl[nforb++] = ch[i]; }
    for (int i = lo; i < hi; i++) {
        int r = ch[i];
        Rays C = cut(R, r, n - plen);
        if (!interior(&C)) { fprintf(stderr, "viable cut with empty interior?\n"); exit(8); }
        for (int q = 0; q < nrel; q++) { int s = st[d][q]; st[d + 1][q] = (int8_t)(s == 0 ? 0 : (s == 2 || s == 3) ? 3 : -1); }
        memcpy(cov[d + 1], cov[d], nsub);
        path[plen++] = r; idx[d] = i;
        search(&C, d + 1);
        plen--;
        free(C.v);
        forb[r] = 1; forbl[nforb++] = r;
        if (stopped) break;
    }
    for (int i = nf0; i < nforb; i++) forb[forbl[i]] = 0;
    nforb = nf0;
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage\n"); return 1; }
    n = atoi(argv[1]); k = atoi(argv[2]); odd = argv[3][0] == 'o';
    if (n > MAXN) return 1;
    quiet = getenv("QUIET") ? atoi(getenv("QUIET")) : 0;
    if (getenv("BUDGET")) budget = atof(getenv("BUDGET"));
    if (getenv("STOPNODES")) stopnodes = atoll(getenv("STOPNODES"));
    if (getenv("RESUME") && getenv("RESUME")[0] && strcmp(getenv("RESUME"), "ROOT")) {
        const char *q = getenv("RESUME"); while (*q) { rpath[rlen++] = atoi(q); while (*q && *q != ',') q++; if (*q) q++; } resuming = rlen > 0;
    }
    if (getenv("GUIDE")) { const char *q = getenv("GUIDE"); int m = 0; while (*q && m < MAXN) { gx[m++] = atoll(q); while (*q && *q != ',') q++; if (*q) q++; } if (m != n) return 1; guided = 1; }
    t0w = now();
    build();
    forb = calloc(nrel, 1);
    for (int d = 0; d <= MAXD; d++) { st[d] = malloc(nrel); cov[d] = malloc(nsub); }
    memset(st[0], -1, nrel); memset(cov[0], 0, nsub);
    Rays R; R.t = n; R.v = calloc((size_t)n * n, sizeof(int64_t));
    for (int j = 0; j < n; j++) R.v[(size_t)j * n + j] = 1;
    fprintf(stderr, "rsearch n=%d k=%d %s relations=%d subsets=%d\n", n, k, odd ? "odd" : "all", nrel, nsub);
    clock_t c0 = clock();
    search(&R, 0);
    if (stopped) { printf("RESUME "); if (!stoplen) printf("ROOT"); for (int i = 0; i < stoplen; i++) printf("%s%d", i ? "," : "", stoppath[i]); printf("\n"); }
    printf("END rsearch n=%d k=%d %s nodes=%lld leaves=%lld dead odd=%lld excl=%lld subset=%lld cpu=%.1fs%s\n", n, k, odd ? "odd" : "all",
           nodes, leaves, d_odd, d_excl, d_sub, (double)(clock() - c0) / CLOCKS_PER_SEC, stopped ? " STOPPED" : "");
    return 0;
}
