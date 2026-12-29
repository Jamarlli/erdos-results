/* ordsearch.c -- exact exhaustive search over ORDERED relation patterns (C version).
 *
 * Decides: is there 0 < x_1 < ... < x_n (positive ODD integers in mode o, positive
 * reals in mode a) such that every (k+1)-subset carries a nonzero {-1,0,1}-relation,
 * i.e. d(X) <= k?
 *
 * Gap coordinates g_1 = x_1, g_m = x_m - x_{m-1}; open cone g > 0.  A relation
 * sum_{i in U} eps_i x_i = 0 becomes c.g = 0 with c_m = sum_{i in U, i >= m} eps_i.
 * In mode o only even supports >= 4 occur (parity; support 2 = equal elements);
 * in mode a supports >= 3.  Patterns whose c has one sign are dropped (impossible).
 *
 * The current flat F (intersection of the chosen relation hyperplanes) is kept through
 * the extreme rays of the closed cone C = F cap R^n_{>=0} (double description method,
 * exact integer arithmetic, combinatorial adjacency test).  Facts used:
 *  - open cone F cap R^n_{>0} nonempty <=> every coordinate is positive on some ray;
 *  - for an open-nonempty cone, a relation c vanishes somewhere on the open cone
 *    <=> c.R takes both signs on the rays, or c.R = 0 on all rays (then c vanishes on F);
 *  - c vanishes on F <=> c.R = 0 for all rays (rays span F).
 * Search: pick an uncovered (k+1)-subset with fewest viable candidate relations, branch.
 * Leaves (all subsets covered) are printed with their equations (x-coordinates) so the
 * odd-realisability test can be done exactly afterwards (python: leafcheck.py).
 * Completeness: as in ordsearch.py.
 *
 * Usage: ordsearch n k o|a [maxnodes]
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

typedef __int128 i128;
#define MAXN 24
#define MAXR 400000

static int n, K, oddmode;
static long long maxnodes = -1;
static int earlystop = 0;
static int knuth = 0; static double kest_sum = 0, kprod = 1;
static unsigned long long rng = 88172645463325252ULL;
static unsigned long long xr(void){ rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }

/* relations */
static int nrel;
static int8_t (*relc)[MAXN];
static uint32_t *relmask;
/* subsets */
static int nsub;
static uint32_t *submask;
static int *subcand_start, *subcand;   /* CSR list of candidate relations per subset */

static long long nodes = 0, leaves = 0, ddcalls = 0, maxrays_seen = 0;
static int maxdepth = 0;

static int64_t gcd64(int64_t a, int64_t b) { if (a < 0) a = -a; if (b < 0) b = -b; while (b) { int64_t t = a % b; a = b; b = t; } return a; }

static void enum_relations(void) {
    relc = malloc(sizeof(*relc) * MAXR);
    relmask = malloc(sizeof(uint32_t) * MAXR);
    nrel = 0;
    for (uint32_t U = 1; U < (1u << n); U++) {
        int s = __builtin_popcount(U);
        if (s < 3 || s > K + 1) continue;
        if (oddmode && (s % 2 == 1 || s < 4)) continue;
        int idx[32], t = 0;
        for (int i = 0; i < n; i++) if (U >> i & 1) idx[t++] = i;
        for (int pat = 0; pat < (1 << (s - 1)); pat++) {
            int eps[32];
            for (int j = 0; j < s - 1; j++) eps[j] = (pat >> j & 1) ? -1 : 1;
            eps[s - 1] = 1;
            int8_t c[MAXN]; int pos = 0, neg = 0;
            for (int m = 0; m < n; m++) {
                int v = 0;
                for (int j = 0; j < s; j++) if (idx[j] >= m) v += eps[j];
                c[m] = (int8_t)v;
                if (v > 0) pos = 1; if (v < 0) neg = 1;
            }
            if (!(pos && neg)) continue;
            if (nrel >= MAXR) { fprintf(stderr, "too many relations\n"); exit(1); }
            memcpy(relc[nrel], c, MAXN);
            relmask[nrel] = U;
            nrel++;
        }
    }
}

static void enum_subsets(void) {
    int cap = 1 << 20;
    submask = malloc(sizeof(uint32_t) * cap);
    nsub = 0;
    for (uint32_t S = 0; S < (1u << n); S++)
        if (__builtin_popcount(S) == K + 1) submask[nsub++] = S;
    subcand_start = malloc(sizeof(int) * (nsub + 1));
    long long tot = 0;
    for (int s = 0; s < nsub; s++)
        for (int r = 0; r < nrel; r++) if ((relmask[r] & ~submask[s]) == 0) tot++;
    subcand = malloc(sizeof(int) * tot);
    long long p = 0;
    for (int s = 0; s < nsub; s++) {
        subcand_start[s] = (int)p;
        for (int r = 0; r < nrel; r++) if ((relmask[r] & ~submask[s]) == 0) subcand[p++] = r;
    }
    subcand_start[nsub] = (int)p;
}

/* rays: array of t vectors of length n (int64) */
typedef struct { int t; int64_t *v; uint32_t *z; } rays_t;   /* z = zero-set mask */

static void ray_norm(int64_t *v, uint32_t *z) {
    int64_t g = 0; for (int i = 0; i < n; i++) g = gcd64(g, v[i]);
    uint32_t zm = 0;
    for (int i = 0; i < n; i++) { if (g > 1) v[i] /= g; if (v[i] == 0) zm |= 1u << i; }
    *z = zm;
}

static int fastdot = 0;
static long long scanned_total = 0; static int64_t maxabs_seen = 0;
static int64_t dotc(const int8_t *c, const int64_t *v) {
    if (fastdot) { int64_t s = 0; for (int i = 0; i < n; i++) s += (int64_t)c[i] * v[i]; return s; }
    i128 s = 0; for (int i = 0; i < n; i++) s += (i128)c[i] * v[i];
    if (s > INT64_MAX || s < INT64_MIN) { fprintf(stderr, "dot overflow\n"); exit(2); }
    return (int64_t)s;
}

/* double description step: intersect cone with hyperplane c.g = 0 */
static rays_t dd(const rays_t *R, const int8_t *c) {
    ddcalls++;
    int t = R->t;
    int64_t *s = malloc(sizeof(int64_t) * t);
    for (int j = 0; j < t; j++) s[j] = dotc(c, R->v + (size_t)j * n);
    int cap = t * 4 + 16, nt = 0;
    rays_t out; out.v = malloc(sizeof(int64_t) * (size_t)cap * n); out.z = malloc(sizeof(uint32_t) * cap);
    for (int j = 0; j < t; j++) if (s[j] == 0) {
        memcpy(out.v + (size_t)nt * n, R->v + (size_t)j * n, sizeof(int64_t) * n);
        out.z[nt] = R->z[j]; nt++;
    }
    for (int p = 0; p < t; p++) if (s[p] > 0)
        for (int q = 0; q < t; q++) if (s[q] < 0) {
            uint32_t zz = R->z[p] & R->z[q];
            int adj = 1;
            for (int r = 0; r < t && adj; r++) if (r != p && r != q && (R->z[r] & zz) == zz) adj = 0;
            if (!adj) continue;
            if (nt == cap) { cap *= 2; out.v = realloc(out.v, sizeof(int64_t) * (size_t)cap * n); out.z = realloc(out.z, sizeof(uint32_t) * cap); }
            int64_t *w = out.v + (size_t)nt * n;
            i128 tmp[MAXN]; i128 g = 0;
            for (int i = 0; i < n; i++) {
                tmp[i] = (i128)s[p] * R->v[(size_t)q * n + i] - (i128)s[q] * R->v[(size_t)p * n + i];
            }
            /* gcd in i128 */
            for (int i = 0; i < n; i++) { i128 a = tmp[i] < 0 ? -tmp[i] : tmp[i]; i128 b = g; while (b) { i128 tt = a % b; a = b; b = tt; } g = a; }
            for (int i = 0; i < n; i++) {
                i128 x = g > 1 ? tmp[i] / g : tmp[i];
                if (x > ((i128)1 << 60) || x < -((i128)1 << 60)) { fprintf(stderr, "ray overflow\n"); exit(2); }
                w[i] = (int64_t)x;
            }
            ray_norm(w, &out.z[nt]);
            nt++;
        }
    free(s);
    out.t = nt;
    return out;
}

static int open_nonempty(const rays_t *R) {
    uint32_t sup = 0, full = (n == 32) ? 0xffffffffu : ((1u << n) - 1);
    for (int j = 0; j < R->t; j++) sup |= ~R->z[j];
    return (sup & full) == full;
}

/* status of relation r at current rays: 0 = vanishes on F, 1 = viable, 2 = not viable */
static int rel_status(const rays_t *R, int r) {
    int pos = 0, neg = 0;
    scanned_total++;
    for (int j = 0; j < R->t; j++) {
        int64_t d = dotc(relc[r], R->v + (size_t)j * n);
        if (d > 0) pos = 1; else if (d < 0) neg = 1;
        if (pos && neg) return 1;
    }
    if (!pos && !neg) return 0;
    return 2;
}

static int path[64], pathlen = 0;

/* x-coordinate vector of relation r: x_m coefficient = c_m - c_{m+1} */
static void rel_x(int r, int64_t *x) { for (int m = 0; m < n; m++) x[m] = relc[r][m] - (m + 1 < n ? relc[r][m + 1] : 0); }
static int oddcheck = 0; static long long oddpruned = 0;
/* does the flat {x : path relations} contain an integer point with all x_i odd?
   Z-kernel basis by unimodular column operations, then F2 test of the all-ones vector. */
static int odd_realisable(void) {
    int r = pathlen;
    static int64_t A[64][MAXN], U[MAXN][MAXN];
    for (int i = 0; i < r; i++) rel_x(path[i], A[i]);
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) U[i][j] = (i == j);
    int p = 0;
    for (int i = 0; i < r && p < n; i++) {
        for (;;) {
            int j0 = -1; int64_t mn = 0;
            for (int j = p; j < n; j++) if (A[i][j]) { int64_t a = A[i][j] < 0 ? -A[i][j] : A[i][j]; if (j0 < 0 || a < mn) { j0 = j; mn = a; } }
            if (j0 < 0) break;
            if (j0 != p) { for (int q = 0; q < r; q++) { int64_t t = A[q][p]; A[q][p] = A[q][j0]; A[q][j0] = t; }
                           for (int q = 0; q < n; q++) { int64_t t = U[q][p]; U[q][p] = U[q][j0]; U[q][j0] = t; } }
            int done = 1;
            for (int j = p + 1; j < n; j++) if (A[i][j]) {
                int64_t qq = A[i][j] / A[i][p];
                for (int q = 0; q < r; q++) A[q][j] -= qq * A[q][p];
                for (int q = 0; q < n; q++) U[q][j] -= qq * U[q][p];
                if (A[i][j]) done = 0;
            }
            if (done) break;
        }
        int nz = 0; for (int j = p; j < n; j++) if (A[i][j]) nz = 1;
        if (nz) p++;
    }
    /* kernel basis = columns p..n-1 of U ; F2 elimination */
    int nb = n - p; uint32_t vec[MAXN]; int nv = 0;
    for (int j = p; j < n; j++) { uint32_t v = 0; for (int q = 0; q < n; q++) if (U[q][j] & 1) v |= 1u << q; vec[nv++] = v; }
    /* reduce */
    uint32_t basis[32] = {0};
    for (int i = 0; i < nv; i++) { uint32_t v = vec[i];
        for (int b = n - 1; b >= 0; b--) if (v >> b & 1) { if (basis[b]) v ^= basis[b]; else { basis[b] = v; break; } } }
    uint32_t t = (n == 32) ? 0xffffffffu : ((1u << n) - 1);
    for (int b = n - 1; b >= 0; b--) if (t >> b & 1) { if (basis[b]) t ^= basis[b]; else return 0; }
    (void)nb;
    return t == 0;
}

static uint8_t *covered;          /* per depth copies */
static int8_t *stat_cache;         /* per node status cache */
static clock_t t0;

static void print_leaf(void) {
    leaves++;
    printf("LEAF depth %d eqs", pathlen);
    for (int i = 0; i < pathlen; i++) {
        int r = path[i];
        printf(" [");
        for (int m = 0; m < n; m++) {
            int cm = relc[r][m], cn = (m + 1 < n) ? relc[r][m + 1] : 0;
            printf("%d%s", cm - cn, m + 1 < n ? "," : "");
        }
        printf("]");
    }
    printf("\n"); fflush(stdout);
}

static void search(rays_t *R, uint8_t *cov, int depth) {
    nodes++;
    if (depth > maxdepth) maxdepth = depth;
    if (R->t > maxrays_seen) maxrays_seen = R->t;
    if (maxnodes > 0 && nodes > maxnodes) return;
    if ((nodes & 0xfff) == 0) {
        fprintf(stderr, "nodes %lld leaves %lld depth %d rays %d maxd %d  %.0fs\n", nodes, leaves, depth, R->t, maxdepth,
                (double)(clock() - t0) / CLOCKS_PER_SEC);
    }
    { int64_t mx = 0; for (size_t q = 0; q < (size_t)R->t * n; q++) { int64_t a = R->v[q] < 0 ? -R->v[q] : R->v[q]; if (a > mx) mx = a; }
      if (mx > maxabs_seen) maxabs_seen = mx; fastdot = (mx < ((int64_t)1 << 55)); }
    if (oddcheck && pathlen > 0 && !odd_realisable()) { oddpruned++; return; }
    /* status cache for this node */
    int8_t *st = malloc(nrel);
    memset(st, -1, nrel);
    uint8_t *mycov = malloc(nsub);
    memcpy(mycov, cov, nsub);
    int best = -1, bestcnt = 1 << 30;
    static int rev = -1; if (rev < 0) rev = getenv("REV") ? 1 : 0;
    /* pass 1 (only with earlystop >= 1): look for an uncovered subset with <= earlystop viable
       relations, abandoning a subset as soon as earlystop+1 viable relations are seen */
    int found = 0;
    if (earlystop >= 1) {
        for (int s0 = 0; s0 < nsub && !found; s0++) {
            int s = rev ? nsub - 1 - s0 : s0;
            if (mycov[s]) continue;
            int cnt = 0, isc = 0, full = 1;
            for (int p = subcand_start[s]; p < subcand_start[s + 1]; p++) {
                int r = subcand[p];
                if (st[r] < 0) st[r] = (int8_t)rel_status(R, r);
                if (st[r] == 0) { isc = 1; break; }
                if (st[r] == 1 && ++cnt > earlystop) { full = 0; break; }
            }
            if (isc) { mycov[s] = 1; continue; }
            if (full && cnt <= earlystop) { best = s; bestcnt = cnt; found = 1; }
        }
    }
    if (!found) {
        best = -1; bestcnt = 1 << 30;
        for (int s0 = 0; s0 < nsub; s0++) {
            int s = rev ? nsub - 1 - s0 : s0;
            if (mycov[s]) continue;
            int cnt = 0, isc = 0;
            for (int p = subcand_start[s]; p < subcand_start[s + 1]; p++) {
                int r = subcand[p];
                if (st[r] < 0) st[r] = (int8_t)rel_status(R, r);
                if (st[r] == 0) { isc = 1; break; }
                if (st[r] == 1) cnt++;
            }
            if (isc) { mycov[s] = 1; continue; }
            if (cnt < bestcnt) { bestcnt = cnt; best = s; if (cnt == 0) break; }
        }
    }
    if (best < 0) { if (knuth && getenv("PROFILE")) fprintf(stderr, "| LEAF\n"); print_leaf(); free(st); free(mycov); return; }
    if (bestcnt == 0) { if (knuth && getenv("PROFILE")) fprintf(stderr, "d%d:0 | dead(bestcnt0)\n", depth); free(st); free(mycov); return; }
    if (knuth) {
        /* collect children that survive, pick one at random */
        int ch[256], nch = 0;
        for (int p = subcand_start[best]; p < subcand_start[best + 1]; p++) {
            int r = subcand[p];
            if (st[r] != 1) continue;
            rays_t R2 = dd(R, relc[r]);
            if (open_nonempty(&R2)) ch[nch++] = r;
            free(R2.v); free(R2.z);
        }
        if (getenv("PROFILE")) fprintf(stderr, "d%d:%d ", depth, nch);
        if (nch == 0 && getenv("PROFILE")) fprintf(stderr, "| dead\n");
        if (nch > 0) {
            kprod *= nch; kest_sum += kprod;
            int r = ch[xr() % nch];
            rays_t R2 = dd(R, relc[r]);
            path[pathlen++] = r;
            search(&R2, mycov, depth + 1);
            pathlen--;
            free(R2.v); free(R2.z);
        }
        free(st); free(mycov);
        return;
    }
    for (int p = subcand_start[best]; p < subcand_start[best + 1]; p++) {
        int r = subcand[p];
        if (st[r] != 1) continue;
        rays_t R2 = dd(R, relc[r]);
        if (open_nonempty(&R2)) {
            path[pathlen++] = r;
            search(&R2, mycov, depth + 1);
            pathlen--;
        }
        free(R2.v); free(R2.z);
        if (maxnodes > 0 && nodes > maxnodes) break;
    }
    free(st); free(mycov);
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: ordsearch n k o|a [maxnodes]\n"); return 1; }
    n = atoi(argv[1]); K = atoi(argv[2]); oddmode = (argv[3][0] == 'o');
    if (argc > 4) maxnodes = atoll(argv[4]);
    if (getenv("EARLY")) earlystop = atoi(getenv("EARLY"));
    if (getenv("ODDCHECK")) oddcheck = 1;
    if (n > MAXN) { fprintf(stderr, "n too large\n"); return 1; }
    enum_relations();
    enum_subsets();
    fprintf(stderr, "n=%d k=%d mode=%s relations=%d subsets=%d\n", n, K, oddmode ? "odd" : "all", nrel, nsub);
    rays_t R; R.t = n; R.v = calloc((size_t)n * n, sizeof(int64_t)); R.z = malloc(sizeof(uint32_t) * n);
    for (int i = 0; i < n; i++) { R.v[(size_t)i * n + i] = 1; ray_norm(R.v + (size_t)i * n, &R.z[i]); }
    uint8_t *cov = calloc(nsub, 1);
    t0 = clock();
    if (getenv("KNUTH")) {
        knuth = atoi(getenv("KNUTH"));
        if (getenv("SEED")) rng = strtoull(getenv("SEED"), 0, 10);
        double tot = 0, tot2 = 0;
        for (int i = 0; i < knuth; i++) {
            kest_sum = 1; kprod = 1;
            search(&R, cov, 0);
            tot += kest_sum; tot2 += kest_sum * kest_sum;
            if ((i + 1) % 100 == 0) fprintf(stderr, "samples %d mean %.3g\n", i + 1, tot / (i + 1));
        }
        double mean = tot / knuth, var = tot2 / knuth - mean * mean;
        printf("KNUTH n=%d k=%d samples=%d estimated nodes=%.4g (sd of mean %.3g) time=%.1fs\n", n, K, knuth, mean,
               var > 0 ? __builtin_sqrt(var / knuth) : 0.0, (double)(clock() - t0) / CLOCKS_PER_SEC);
        return 0;
    }
    search(&R, cov, 0);
    fprintf(stderr, "odd-pruned nodes %lld\n", oddpruned);
    fprintf(stderr, "status evaluations %lld (%.1f per node), max |ray entry| %lld\n", scanned_total, (double)scanned_total / nodes, (long long)maxabs_seen);
    printf("DONE n=%d k=%d mode=%s nodes=%lld leaves=%lld maxdepth=%d ddcalls=%lld maxrays=%lld time=%.1fs%s\n",
           n, K, oddmode ? "odd" : "all", nodes, leaves, maxdepth, ddcalls, maxrays_seen,
           (double)(clock() - t0) / CLOCKS_PER_SEC, (maxnodes > 0 && nodes > maxnodes) ? " (TRUNCATED)" : "");
    return 0;
}
