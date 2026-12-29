/* indep2.c -- indep.c with a two-pass subset scan (abandons subsets that cannot be chosen) and a
 * Knuth tree-size estimator (KNUTH=probes, SEED=..).  Same mathematics and same tree as indep.c.
 *
 * indep.c -- independent exhaustive search (written from scratch in session 3; shares no
 * code with ordsearch*.c).
 *
 * Question.  Are there reals 0 < x_1 < ... < x_n (odd integers in mode o) such that every
 * (k+1)-subset carries a nonzero {-1,0,1}-relation, i.e. d({x_i}) <= k ?
 *
 * Method.  Coordinates are the x_i themselves.  Kbar = {x_1 >= 0, x_{i+1} - x_i >= 0} is a
 * pointed cone; K is its interior.  A node is a linear flat L (the common zero set of the
 * relations imposed on the path) together with a list of excluded relations.  Its region is
 * the set of points of K n L (odd integer points in mode o) at which no excluded relation
 * vanishes.  The extreme rays of Kbar n L are kept exactly (double description, one
 * hyperplane per tree edge, combinatorial adjacency test on the n tight-constraint masks).
 *
 *  - a relation is "viable" if it takes both signs on the rays, "dead" if it is one-signed
 *    and not identically zero (then it is nonzero on K n L), and "vanishing" if it is zero
 *    on every ray (then it vanishes on L, because K n L is open in L and nonempty);
 *  - branching: take an uncovered (k+1)-subset T (no relation supported in T vanishes on
 *    L); every point of the region makes T dependent through a viable, non-excluded relation
 *    r_1,...,r_m of T; child i imposes r_i = 0 and excludes r_1..r_{i-1}; the children
 *    partition the region;
 *  - a node dies if K n L is empty, if an excluded relation vanishes on L, if the chosen
 *    subset has no viable non-excluded relation, or (mode o) if L has no integer point with
 *    all coordinates odd (tested by integer solvability of A y = -A 1 / 2, x = 1 + 2y, via
 *    integer column echelon form -- a different test from the one in ordsearch2.c);
 *  - a leaf (every subset covered) is a genuine family of solutions: an explicit odd point
 *    z + 2 M p (z all-odd kernel vector, p interior point) is printed for checking.
 *
 * Subset order (different from ordsearch2's reverse colex): decreasing lexicographic order
 * of the increasing index tuples, so the search first covers all (k+1)-subsets of the top
 * k+2 elements, then of the top k+3, and so on.  Branching subset: the first uncovered one
 * with at most one viable non-excluded relation, otherwise the one with the fewest.
 *
 * Usage: indep n k o|a      env: GUIDE=x1,...,xn (follow only the child containing that
 *        increasing point; positive/negative control), MAXNODES=..., QUIET=1
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

typedef __int128 i128;
#define MAXN 20
#define MAXDEP 64

static int n, K, oddmode;
/* relations, sparse: support indices and signs */
static int nrel;
static int8_t (*ridx)[8], (*rsgn)[8];
static int8_t *rlen;
static uint32_t *rmask;
/* subsets */
static int nsub;
static uint32_t *smask;
static int *sc_start, *sc_list;

static long long nodes = 0, leaves = 0, dead_odd = 0, dead_excl = 0, dead_subset = 0, dead_empty = 0;
static long long maxnodes = -1;
static int quiet = 0;
static int guided = 0;
static int64_t guide[MAXN];

/* ---------------- relations and subsets ---------------- */
static int allowed_support(int s) {
    if (s < 3 || s > K + 1) return 0;            /* support 2 impossible: distinct positive */
    if (oddmode && (s % 2)) return 0;            /* parity: odd x, odd support => odd sum */
    return 1;
}

static void build(void) {
    int cap = 1 << 16;
    ridx = malloc(sizeof(*ridx) * cap); rsgn = malloc(sizeof(*rsgn) * cap);
    rlen = malloc(cap); rmask = malloc(sizeof(uint32_t) * cap);
    nrel = 0;
    for (uint32_t U = 1; U < (1u << n); U++) {
        int s = __builtin_popcount(U);
        if (!allowed_support(s)) continue;
        int id[8], t = 0;
        for (int i = 0; i < n; i++) if (U >> i & 1) id[t++] = i;
        for (int pat = 0; pat < (1 << (s - 1)); pat++) {
            int e[8];
            e[0] = 1;
            for (int j = 1; j < s; j++) e[j] = (pat >> (j - 1) & 1) ? -1 : 1;
            /* value on the root rays r_j = 1_{[j,n)} : c_j = sum_{i >= j} e_i ; drop if one-signed */
            int pos = 0, neg = 0;
            for (int j = 0; j < n; j++) {
                int c = 0;
                for (int q = 0; q < s; q++) if (id[q] >= j) c += e[q];
                if (c > 0) pos = 1;
                if (c < 0) neg = 1;
            }
            if (!(pos && neg)) continue;
            if (nrel == cap) {
                cap *= 2;
                ridx = realloc(ridx, sizeof(*ridx) * cap); rsgn = realloc(rsgn, sizeof(*rsgn) * cap);
                rlen = realloc(rlen, cap); rmask = realloc(rmask, sizeof(uint32_t) * cap);
            }
            for (int q = 0; q < s; q++) { ridx[nrel][q] = (int8_t)id[q]; rsgn[nrel][q] = (int8_t)e[q]; }
            rlen[nrel] = (int8_t)s; rmask[nrel] = U; nrel++;
        }
    }
    /* subsets of size k+1 in decreasing lexicographic order of increasing index tuples */
    int m = K + 1;
    int cnt = 0, cap2 = 1 << 12;
    smask = malloc(sizeof(uint32_t) * cap2);
    int a[16];
    for (int i = 0; i < m; i++) a[i] = n - m + i;     /* largest tuple first */
    for (;;) {
        uint32_t S = 0; for (int i = 0; i < m; i++) S |= 1u << a[i];
        if (cnt == cap2) { cap2 *= 2; smask = realloc(smask, sizeof(uint32_t) * cap2); }
        smask[cnt++] = S;
        /* predecessor in lex order: find rightmost i that can be decreased */
        int i = m - 1;
        while (i >= 0 && a[i] == (i == 0 ? 0 : a[i - 1] + 1)) i--;
        if (i < 0) break;
        a[i]--;
        for (int j = i + 1; j < m; j++) a[j] = n - m + j;
    }
    nsub = cnt;
    sc_start = malloc(sizeof(int) * (nsub + 1));
    long long tot = 0;
    for (int s = 0; s < nsub; s++) for (int r = 0; r < nrel; r++) if ((rmask[r] & ~smask[s]) == 0) tot++;
    sc_list = malloc(sizeof(int) * tot);
    long long p = 0;
    for (int s = 0; s < nsub; s++) {
        sc_start[s] = (int)p;
        for (int r = 0; r < nrel; r++) if ((rmask[r] & ~smask[s]) == 0) sc_list[p++] = r;
    }
    sc_start[nsub] = (int)p;
}

/* ---------------- rays ---------------- */
typedef struct { int t; int64_t *v; uint32_t *z; } rays_t;
#define RAYMAX ((int64_t)1 << 58)

static uint32_t tight_mask(const int64_t *v) {
    uint32_t z = 0;
    if (v[0] == 0) z |= 1u;
    for (int i = 1; i < n; i++) if (v[i] == v[i - 1]) z |= 1u << i;
    return z;
}
static inline int64_t rdot(int r, const int64_t *v) {
    int64_t s = 0;
    for (int q = 0; q < rlen[r]; q++) s += rsgn[r][q] * v[ridx[r][q]];
    return s;
}
static i128 gcd128(i128 a, i128 b) { if (a < 0) a = -a; if (b < 0) b = -b; while (b) { i128 t = a % b; a = b; b = t; } return a; }

/* intersect cone with hyperplane of relation r; vals[j] = value of r on ray j */
static rays_t cut(const rays_t *R, int r, int64_t *vals) {
    int t = R->t;
    for (int j = 0; j < t; j++) vals[j] = rdot(r, R->v + (size_t)j * n);
    int cap = 2 * t + 8, nt = 0;
    rays_t o; o.v = malloc(sizeof(int64_t) * (size_t)cap * n); o.z = malloc(sizeof(uint32_t) * cap);
    for (int j = 0; j < t; j++) if (vals[j] == 0) {
        memcpy(o.v + (size_t)nt * n, R->v + (size_t)j * n, sizeof(int64_t) * n); o.z[nt++] = R->z[j];
    }
    for (int p = 0; p < t; p++) {
        if (vals[p] <= 0) continue;
        for (int q = 0; q < t; q++) {
            if (vals[q] >= 0) continue;
            uint32_t zz = R->z[p] & R->z[q];
            int adj = 1;
            for (int u = 0; u < t; u++) {
                if (u == p || u == q) continue;
                if ((R->z[u] & zz) == zz) { adj = 0; break; }
            }
            if (!adj) continue;
            i128 w[MAXN], g = 0;
            for (int i = 0; i < n; i++) {
                w[i] = (i128)vals[p] * R->v[(size_t)q * n + i] - (i128)vals[q] * R->v[(size_t)p * n + i];
                g = gcd128(g, w[i]);
            }
            if (nt == cap) { cap *= 2; o.v = realloc(o.v, sizeof(int64_t) * (size_t)cap * n); o.z = realloc(o.z, sizeof(uint32_t) * cap); }
            int64_t *dst = o.v + (size_t)nt * n;
            for (int i = 0; i < n; i++) {
                i128 x = w[i] / g;
                if (x >= RAYMAX || x <= -RAYMAX) { fprintf(stderr, "ray entry overflow\n"); exit(2); }
                dst[i] = (int64_t)x;
            }
            o.z[nt] = tight_mask(dst);
            nt++;
        }
    }
    o.t = nt;
    return o;
}
static int interior_nonempty(const rays_t *R) {
    uint32_t all = (n == 32) ? 0xffffffffu : ((1u << n) - 1), cov = 0;
    for (int j = 0; j < R->t; j++) cov |= ~R->z[j];
    return (cov & all) == all;
}

/* ---------------- odd test: integer solvability of A y = b, b = -A*1/2 ---------------- */
static int path[MAXDEP], plen = 0;
static int odd_ok(int64_t *zout) {
    int m = plen;
    static int64_t H[MAXDEP][MAXN];
    int64_t b[MAXDEP];
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < n; j++) H[i][j] = 0;
        int64_t s = 0;
        for (int q = 0; q < rlen[path[i]]; q++) { H[i][ridx[path[i]][q]] = rsgn[path[i]][q]; s += rsgn[path[i]][q]; }
        if (s % 2) return 0;          /* cannot happen in mode o */
        b[i] = -s / 2;
    }
    /* integer column echelon form by unimodular column operations; track U to recover y */
    static int64_t U[MAXN][MAXN];
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) U[i][j] = (i == j);
    int piv[MAXDEP], p = 0;
    for (int i = 0; i < m; i++) {
        piv[i] = -1;
        if (p >= n) continue;
        for (;;) {
            int jmin = -1;
            for (int j = p; j < n; j++) if (H[i][j] != 0 && (jmin < 0 || llabs(H[i][j]) < llabs(H[i][jmin]))) jmin = j;
            if (jmin < 0) break;
            if (jmin != p) {
                for (int q = 0; q < m; q++) { int64_t t = H[q][p]; H[q][p] = H[q][jmin]; H[q][jmin] = t; }
                for (int q = 0; q < n; q++) { int64_t t = U[q][p]; U[q][p] = U[q][jmin]; U[q][jmin] = t; }
            }
            int clean = 1;
            for (int j = p + 1; j < n; j++) {
                if (H[i][j] == 0) continue;
                int64_t f = H[i][j] / H[i][p];
                for (int q = 0; q < m; q++) {
                    i128 h = (i128)H[q][j] - (i128)f * H[q][p];
                    if (h > ((i128)1 << 50) || h < -((i128)1 << 50)) { fprintf(stderr, "odd test overflow H\n"); exit(2); }
                    H[q][j] = (int64_t)h;
                }
                for (int q = 0; q < n; q++) {
                    U[q][j] -= f * U[q][p];
                    if (llabs(U[q][j]) > ((int64_t)1 << 40)) { fprintf(stderr, "odd test overflow\n"); exit(2); }
                }
                if (H[i][j] != 0) clean = 0;
            }
            if (clean) break;
        }
        if (H[i][p] != 0) { piv[i] = p; p++; }
    }
    /* H w = b, H lower echelon in columns 0..p-1, columns >= p zero */
    int64_t w[MAXN];
    for (int j = 0; j < n; j++) w[j] = 0;
    for (int i = 0; i < m; i++) {
        i128 s = b[i];
        int lim = (piv[i] >= 0) ? piv[i] : p;
        for (int j = 0; j < lim; j++) s -= (i128)H[i][j] * w[j];
        if (piv[i] >= 0) {
            if (s % H[i][piv[i]] != 0) return 0;
            i128 x = s / H[i][piv[i]];
            if (x > ((i128)1 << 50) || x < -((i128)1 << 50)) { fprintf(stderr, "odd test overflow 2\n"); exit(2); }
            w[piv[i]] = (int64_t)x;
        } else if (s != 0) return 0;
    }
    if (zout) {   /* y = U w, z = 1 + 2y */
        for (int q = 0; q < n; q++) {
            i128 y = 0;
            for (int j = 0; j < n; j++) y += (i128)U[q][j] * w[j];
            zout[q] = (int64_t)(1 + 2 * y);
        }
    }
    return 1;
}

/* ---------------- search ---------------- */
static uint8_t *forb;
static int forb_list[1 << 16], nforb = 0;
static int8_t *st_stack[MAXDEP + 1];
static uint8_t *cov_stack[MAXDEP + 1];
static uint16_t *wp_stack[MAXDEP + 1], *wn_stack[MAXDEP + 1];
static int *act_stack[MAXDEP + 1], act_n[MAXDEP + 1];

/* status codes: -1 unknown; 0 vanishes on L; 1 viable; 2 one-signed nonzero;
   3 one-signed at an ancestor (here 0 or 2); 4 viable at an ancestor (re-evaluate) */
static int status(const rays_t *R, int depth, int r) {
    int8_t *st = st_stack[depth];
    int s = st[r];
    if (s == 0 || s == 1 || s == 2) return s;
    uint16_t *wp = wp_stack[depth], *wn = wn_stack[depth];
    int ip = -1, in = -1;
    if (s == 3) {
        for (int j = 0; j < R->t; j++) if (rdot(r, R->v + (size_t)j * n) != 0) { ip = j; break; }
        if (ip < 0) { st[r] = 0; return 0; }
        st[r] = 2; wp[r] = (uint16_t)ip;
    } else {
        for (int j = 0; j < R->t; j++) {
            int64_t d = rdot(r, R->v + (size_t)j * n);
            if (d > 0 && ip < 0) ip = j;
            if (d < 0 && in < 0) in = j;
            if (ip >= 0 && in >= 0) break;
        }
        if (ip >= 0 && in >= 0) { st[r] = 1; wp[r] = (uint16_t)ip; wn[r] = (uint16_t)in; }
        else if (ip < 0 && in < 0) { st[r] = 0; return 0; }
        else { st[r] = 2; wp[r] = (uint16_t)(ip >= 0 ? ip : in); }
    }
    act_stack[depth][act_n[depth]++] = r;
    return st[r];
}

static void print_leaf(const rays_t *R) {
    leaves++;
    int64_t z[MAXN];
    int ok = oddmode ? odd_ok(z) : 1;
    if (!oddmode) for (int i = 0; i < n; i++) z[i] = 0;
    /* interior point p = sum of rays */
    i128 p[MAXN];
    for (int i = 0; i < n; i++) { p[i] = 0; for (int j = 0; j < R->t; j++) p[i] += R->v[(size_t)j * n + i]; }
    /* choose M with x = z + 2 M p increasing and positive */
    i128 M = 1;
    for (int i = 0; i < n; i++) {
        i128 gap = p[i] - (i ? p[i - 1] : 0), dz = z[i] - (i ? z[i - 1] : 0);
        if (gap <= 0) { fprintf(stderr, "leaf interior point not interior\n"); exit(5); }
        i128 need = (-dz) / (2 * gap) + 1;
        if (need > M) M = need;
    }
    printf("LEAF depth %d odd_ok %d point", plen, ok);
    for (int i = 0; i < n; i++) printf("%s%lld", i ? "," : " ", (long long)(z[i] + 2 * M * p[i]));
    printf(" eqs");
    for (int i = 0; i < plen; i++) {
        int r = path[i]; printf(" [");
        for (int q = 0; q < rlen[r]; q++) printf("%s%c%d", q ? " " : "", rsgn[r][q] > 0 ? '+' : '-', ridx[r][q] + 1);
        printf("]");
    }
    printf("\n"); fflush(stdout);
}

/* resumable runs: BUDGET = wall seconds; the run stops at a node boundary and prints
   RESUME <child-index path of the first unexplored node>; RESUME=<path> restarts there */
static double budget = 0, wall0 = 0; static long long stopnodes = 0;
static int stopped = 0, stop_len = 0, stop_path[MAXDEP], idx_path[MAXDEP];
static int resuming = 0, resume_len = 0, resume_path[MAXDEP];
static double wallnow(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return ts.tv_sec + 1e-9 * ts.tv_nsec; }

/* scan subset s: 1 if covered; else 0 and *cnt = number of viable non-excluded relations, the
   count stopping (and the subset abandoned) as soon as it exceeds limit */
static int scan(const rays_t *R, int depth, int s, int limit, int *cnt) {
    int8_t *st = st_stack[depth];
    int a = sc_start[s], b = sc_start[s + 1], c = 0;
    for (int p = a; p < b; p++) {
        int r = sc_list[p], x = st[r];
        if (x == 0) return 1;
        if (x == 1 && !forb[r] && ++c > limit) { *cnt = c; return 0; }
    }
    for (int p = a; p < b; p++) {
        int r = sc_list[p], x = st[r];
        if (x != -1 && x != 4) continue;
        x = status(R, depth, r);
        if (x == 0) return 1;
        if (x == 1 && !forb[r] && ++c > limit) { *cnt = c; return 0; }
    }
    for (int p = a; p < b; p++) {
        int r = sc_list[p];
        if (st[r] != 3) continue;
        if (status(R, depth, r) == 0) return 1;
    }
    *cnt = c; return 0;
}

static int knuth = 0; static double kprod = 1, kest = 0;
static unsigned long long rng = 0x9E3779B97F4A7C15ULL;
static unsigned long long xrand(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }

static int guide_vanishes(int r) { int64_t s = 0; for (int q = 0; q < rlen[r]; q++) s += rsgn[r][q] * guide[(int)ridx[r][q]]; return s == 0; }

static void search(const rays_t *R, int depth) {
    if (stopped) return;
    if (!resuming && ((budget > 0 && (nodes & 63) == 0 && wallnow() - wall0 > budget) || (stopnodes > 0 && nodes >= stopnodes))) {
        stopped = 1; stop_len = depth; memcpy(stop_path, idx_path, sizeof(int) * depth); return;
    }
    if (resuming && depth == resume_len) resuming = 0;
    nodes++;
    if (maxnodes > 0 && nodes > maxnodes) return;
    if (!quiet && (nodes & 0xffff) == 0) fprintf(stderr, "nodes %lld leaves %lld depth %d rays %d\n", nodes, leaves, depth, R->t);
    if (oddmode && plen > 0 && !odd_ok(NULL)) { dead_odd++; if (guided) printf("GUIDE dies: odd test, depth %d\n", depth); return; }
    for (int i = 0; i < nforb; i++)
        if (status(R, depth, forb_list[i]) == 0) { dead_excl++; if (guided) printf("GUIDE dies: excluded relation vanishes, depth %d\n", depth); return; }
    uint8_t *cov = cov_stack[depth];
    int best = -1, bestc = 1 << 30;
    for (int s = 0; s < nsub; s++) {           /* pass A: first subset with <= 1 viable */
        if (cov[s]) continue;
        int c;
        if (scan(R, depth, s, 1, &c)) { cov[s] = 1; continue; }
        if (c <= 1) { best = s; bestc = c; break; }
    }
    if (best < 0) {                            /* pass B: fewest viable (all have >= 2) */
        for (int s = 0; s < nsub; s++) {
            if (cov[s]) continue;
            int c, lim = (best < 0) ? (1 << 29) : bestc - 1;
            if (scan(R, depth, s, lim, &c)) { cov[s] = 1; continue; }
            if (c < bestc) { bestc = c; best = s; if (c <= 2) break; }
        }
    }
    if (best < 0) { print_leaf(R); if (guided) printf("GUIDE reaches a leaf, depth %d\n", depth); return; }
    if (bestc == 0) { dead_subset++; if (guided) printf("GUIDE dies: dead subset, depth %d\n", depth); return; }
    int ch[512], nch = 0;
    for (int p = sc_start[best]; p < sc_start[best + 1]; p++) {
        int r = sc_list[p];
        if (st_stack[depth][r] == 1 && !forb[r]) ch[nch++] = r;
    }
    int lo = 0, hi = nch;
    if (guided) {
        int g = -1;
        for (int i = 0; i < nch; i++) if (guide_vanishes(ch[i])) { g = i; break; }
        if (g < 0) { printf("GUIDE dies: no child contains the point, depth %d\n", depth); return; }
        lo = g; hi = g + 1;
    }
    if (resuming) {
        if (depth >= resume_len || resume_path[depth] >= nch) { fprintf(stderr, "bad resume path\n"); exit(3); }
        lo = resume_path[depth];
    }
    if (depth == 0 && !quiet && !knuth) fprintf(stderr, "root: %d children\n", nch);
    if (knuth) {
        int surv[512], ns = 0;
        int64_t *vv = malloc(sizeof(int64_t) * (R->t + 1));
        for (int i = 0; i < nch; i++) { rays_t C = cut(R, ch[i], vv); if (interior_nonempty(&C)) surv[ns++] = i; free(C.v); free(C.z); }
        free(vv);
        if (ns == 0) return;
        kprod *= ns; kest += kprod;
        lo = surv[xrand() % ns]; hi = lo + 1;
    }
    int nf0 = nforb;
    for (int i = 0; i < lo; i++) { forb[ch[i]] = 1; forb_list[nforb++] = ch[i]; }
    int64_t *vals = malloc(sizeof(int64_t) * (R->t + 1));
    for (int i = lo; i < hi; i++) {
        int r = ch[i];
        rays_t C = cut(R, r, vals);
        if (C.t > 65000) { fprintf(stderr, "too many rays\n"); exit(2); }
        if (interior_nonempty(&C)) {
            /* child statuses: 0 stays 0; 1 -> 1 if both witnesses survive, else 4; 2 -> 2 if
               the witness survives, else 3; 3,4,-1 unchanged */
            int8_t *cs = st_stack[depth + 1], *ps = st_stack[depth];
            memcpy(cs, ps, nrel);
            int *kmap = malloc(sizeof(int) * (R->t + 1)), kk = 0;
            for (int j = 0; j < R->t; j++) kmap[j] = (vals[j] == 0) ? kk++ : -1;
            uint16_t *pwp = wp_stack[depth], *pwn = wn_stack[depth], *cwp = wp_stack[depth + 1], *cwn = wn_stack[depth + 1];
            act_n[depth + 1] = 0;
            for (int a = 0; a < act_n[depth]; a++) {
                int q = act_stack[depth][a];
                if (ps[q] == 1) {
                    int u = kmap[pwp[q]], v = kmap[pwn[q]];
                    if (u >= 0 && v >= 0) { cwp[q] = (uint16_t)u; cwn[q] = (uint16_t)v; act_stack[depth + 1][act_n[depth + 1]++] = q; }
                    else cs[q] = 4;
                } else if (ps[q] == 2) {
                    int u = kmap[pwp[q]];
                    if (u >= 0) { cwp[q] = (uint16_t)u; act_stack[depth + 1][act_n[depth + 1]++] = q; }
                    else cs[q] = 3;
                }
            }
            free(kmap);
            memcpy(cov_stack[depth + 1], cov, nsub);
            path[plen++] = r;
            idx_path[depth] = i;
            search(&C, depth + 1);
            plen--;
        } else dead_empty++;
        free(C.v); free(C.z);
        forb[r] = 1; forb_list[nforb++] = r;
        if (maxnodes > 0 && nodes > maxnodes) break;
        if (stopped) break;
    }
    free(vals);
    for (int i = nf0; i < nforb; i++) forb[forb_list[i]] = 0;
    nforb = nf0;
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: indep n k o|a\n"); return 1; }
    n = atoi(argv[1]); K = atoi(argv[2]); oddmode = (argv[3][0] == 'o');
    if (n > MAXN || n < K + 1) { fprintf(stderr, "bad n\n"); return 1; }
    if (getenv("MAXNODES")) maxnodes = atoll(getenv("MAXNODES"));
    if (getenv("QUIET")) quiet = atoi(getenv("QUIET"));
    if (getenv("GUIDE")) {
        const char *q = getenv("GUIDE"); int m = 0;
        while (*q && m < MAXN) { guide[m++] = atoll(q); while (*q && *q != ',') q++; if (*q == ',') q++; }
        if (m != n) { fprintf(stderr, "GUIDE needs n values\n"); return 1; }
        for (int i = 0; i < n; i++) if (guide[i] <= (i ? guide[i - 1] : 0)) { fprintf(stderr, "GUIDE must be increasing positive\n"); return 1; }
        guided = 1;
    }
    if (getenv("BUDGET")) budget = atof(getenv("BUDGET"));
    if (getenv("STOPNODES")) stopnodes = atoll(getenv("STOPNODES"));
    if (getenv("RESUME") && getenv("RESUME")[0] && strcmp(getenv("RESUME"), "ROOT") != 0) {
        const char *q = getenv("RESUME");
        while (*q) { resume_path[resume_len++] = atoi(q); while (*q && *q != ',') q++; if (*q == ',') q++; }
        resuming = resume_len > 0;
    }
    wall0 = wallnow();
    build();
    forb = calloc(nrel, 1);
    for (int d = 0; d <= MAXDEP; d++) {
        st_stack[d] = malloc(nrel); cov_stack[d] = malloc(nsub);
        wp_stack[d] = malloc(sizeof(uint16_t) * nrel); wn_stack[d] = malloc(sizeof(uint16_t) * nrel);
        act_stack[d] = malloc(sizeof(int) * nrel); act_n[d] = 0;
    }
    memset(st_stack[0], -1, nrel); memset(cov_stack[0], 0, nsub);
    rays_t R; R.t = n; R.v = calloc((size_t)n * n, sizeof(int64_t)); R.z = malloc(sizeof(uint32_t) * n);
    for (int j = 0; j < n; j++) { for (int i = j; i < n; i++) R.v[(size_t)j * n + i] = 1; R.z[j] = tight_mask(R.v + (size_t)j * n); }
    fprintf(stderr, "indep n=%d k=%d mode=%s relations=%d subsets=%d\n", n, K, oddmode ? "odd" : "all", nrel, nsub);
    clock_t t0 = clock();
    if (getenv("KNUTH")) {
        knuth = atoi(getenv("KNUTH"));
        if (getenv("SEED")) rng = strtoull(getenv("SEED"), 0, 10) | 1;
        double sum = 0, sum2 = 0;
        for (int i = 0; i < knuth; i++) {
            kprod = 1; kest = 1;
            memset(st_stack[0], -1, nrel); memset(cov_stack[0], 0, nsub); act_n[0] = 0;
            search(&R, 0);
            sum += kest; sum2 += kest * kest;
        }
        double mean = sum / knuth, var = sum2 / knuth - mean * mean;
        printf("KNUTH n=%d k=%d probes=%d estimate=%.4g sd_of_mean=%.3g probe_nodes=%lld time=%.1fs\n", n, K, knuth, mean,
               var > 0 ? __builtin_sqrt(var / knuth) : 0.0, nodes, (double)(clock() - t0) / CLOCKS_PER_SEC);
        return 0;
    }
    search(&R, 0);
    if (stopped) {
        printf("RESUME ");
        if (stop_len == 0) printf("ROOT");
        for (int i = 0; i < stop_len; i++) printf("%s%d", i ? "," : "", stop_path[i]);
        printf("\n");
    }
    printf("DONE indep n=%d k=%d mode=%s nodes=%lld leaves=%lld dead: odd=%lld excl=%lld subset=%lld empty=%lld time=%.1fs%s\n",
           n, K, oddmode ? "odd" : "all", nodes, leaves, dead_odd, dead_excl, dead_subset, dead_empty,
           (double)(clock() - t0) / CLOCKS_PER_SEC, (maxnodes > 0 && nodes > maxnodes) ? " TRUNCATED" : stopped ? " STOPPED (see RESUME)" : "");
    return 0;
}
