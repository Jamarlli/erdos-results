/* ordsearch2.c -- ordered relation search (same mathematics as ordsearch.c), faster:
 *
 *  1. statuses are inherited from the parent node: a relation that is one-signed on the
 *     parent cone (status 2) stays one-signed on the child cone, so at the child it only
 *     needs a "does it vanish identically" test (first nonzero dot product exits);
 *     status 0 (vanishes on the flat) is inherited as is;
 *  2. sibling exclusion: when the children of a node are the viable relations r_1..r_k of
 *     one uncovered subset, child i also assumes r_1..r_{i-1} are NOT satisfied
 *     (a partition of the search space, no flat is reached twice).  Excluded relations
 *     cannot cover a subset, and a node whose flat lies inside an excluded hyperplane is
 *     empty;
 *  3. dot products in int32, rays stored coordinate-major in blocks of 8 (vectorisable),
 *     used only while every ray entry is < 2^24 (exact: |dot| < 2^31); otherwise the
 *     exact int64/int128 path of ordsearch.c is used.
 *
 * Decides: are there positive (odd in mode o) x_1 < ... < x_n with every (k+1)-subset
 * carrying a nonzero {-1,0,1}-relation (d <= k)?  Leaves are printed as in ordsearch.c.
 * Options (environment): REV=1 scan subsets top-down; EARLY=e two-pass choice of the
 * branching subset; ODDCHECK=1 prune flats without an all-odd integer point;
 * KNUTH=s (SEED=..) Knuth tree-size estimate; NOEXCL=1 disables sibling exclusion.
 * Extra: SPLIT=a/b explores only root children with index = a mod b (for chunked runs).
 *
 * Usage: ordsearch2 n k o|a [maxnodes]
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

typedef __int128 i128;
#define MAXN 24
#define MAXR 400000
#define MAXDEPTH 64

static int n, K, oddmode;
static long long maxnodes = -1;
static int earlystop = 0, rev = 0, oddcheck = 0, excl = 1;
static int knuth = 0; static double kest_sum = 0, kprod = 1;
static int split_a = 0, split_b = 1;
static unsigned long long rng = 88172645463325252ULL;
static unsigned long long xr(void){ rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }

static int nrel;
static int8_t (*relc)[MAXN];
static int32_t (*relc32)[MAXN];
static uint32_t *relmask;
static int nsub;
static uint32_t *submask;
static int *subcand_start, *subcand;

static long long nodes = 0, leaves = 0, ddcalls = 0, maxrays_seen = 0, oddpruned = 0, exclpruned = 0;
static long long ev_full = 0, ev_van = 0, slowpath = 0;
static int maxdepth = 0;
static uint8_t *forb;
static clock_t t0;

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
            memset(c, 0, MAXN);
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
    relc32 = malloc(sizeof(*relc32) * nrel);
    for (int r = 0; r < nrel; r++) for (int m = 0; m < MAXN; m++) relc32[r][m] = relc[r][m];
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

/* rays: exact int64 vectors (row-major) + zero masks; plus an int32 coordinate-major copy */
typedef struct { int t, tpad, fast; int64_t *v; uint32_t *z; int32_t *vt; } rays_t;

static void ray_norm(int64_t *v, uint32_t *z) {
    int64_t g = 0; for (int i = 0; i < n; i++) g = gcd64(g, v[i]);
    uint32_t zm = 0;
    for (int i = 0; i < n; i++) { if (g > 1) v[i] /= g; if (v[i] == 0) zm |= 1u << i; }
    *z = zm;
}

static void make_fast(rays_t *R) {
    int64_t mx = 0;
    for (size_t q = 0; q < (size_t)R->t * n; q++) { int64_t a = R->v[q] < 0 ? -R->v[q] : R->v[q]; if (a > mx) mx = a; }
    R->fast = mx < ((int64_t)1 << 24);
    R->tpad = (R->t + 7) & ~7;
    R->vt = NULL;
    if (!R->fast) return;
    R->vt = calloc((size_t)n * R->tpad, sizeof(int32_t));
    for (int j = 0; j < R->t; j++) for (int m = 0; m < n; m++) R->vt[(size_t)m * R->tpad + j] = (int32_t)R->v[(size_t)j * n + m];
}
static void free_rays(rays_t *R) { free(R->v); free(R->z); free(R->vt); }

static int64_t dot_exact(const int8_t *c, const int64_t *v) {
    i128 s = 0; for (int i = 0; i < n; i++) s += (i128)c[i] * v[i];
    if (s > INT64_MAX || s < INT64_MIN) { fprintf(stderr, "dot overflow\n"); exit(2); }
    return (int64_t)s;
}

/* full status: 0 vanishes on the flat, 1 both signs (viable), 2 one sign */
/* full status with witnesses: 1 -> *wa positive ray, *wb negative ray; 2 -> *wa a nonzero ray
   (ray indices < 255, else 255 = none) */
static int status_full(const rays_t *R, int r, uint8_t *wa, uint8_t *wb) {
    ev_full++;
    int ip = -1, in = -1;
    if (R->fast) {
        const int32_t *c = relc32[r];
        for (int j0 = 0; j0 < R->tpad; j0 += 8) {
            int32_t acc[8] = {0,0,0,0,0,0,0,0};
            for (int m = 0; m < n; m++) {
                int32_t cm = c[m]; if (!cm) continue;
                const int32_t *col = R->vt + (size_t)m * R->tpad + j0;
                for (int k = 0; k < 8; k++) acc[k] += cm * col[k];
            }
            for (int k = 0; k < 8; k++) { if (acc[k] > 0 && ip < 0) ip = j0 + k; if (acc[k] < 0 && in < 0) in = j0 + k; }
            if (ip >= 0 && in >= 0) break;
        }
    } else {
        slowpath++;
        for (int j = 0; j < R->t; j++) {
            int64_t d = dot_exact(relc[r], R->v + (size_t)j * n);
            if (d > 0 && ip < 0) ip = j; if (d < 0 && in < 0) in = j;
            if (ip >= 0 && in >= 0) break;
        }
    }
    if (ip >= 0 && in >= 0) { *wa = ip < 255 ? ip : 255; *wb = in < 255 ? in : 255; return 1; }
    if (ip < 0 && in < 0) return 0;
    int w = ip >= 0 ? ip : in; *wa = w < 255 ? w : 255;
    return 2;
}
/* vanishing test for a relation known to be one-signed on an ancestor cone: 0 or 2 (*wa nonzero ray) */
static int status_van(const rays_t *R, int r, uint8_t *wa) {
    ev_van++;
    if (R->fast) {
        const int32_t *c = relc32[r];
        for (int j0 = 0; j0 < R->tpad; j0 += 8) {
            int32_t acc[8] = {0,0,0,0,0,0,0,0};
            for (int m = 0; m < n; m++) {
                int32_t cm = c[m]; if (!cm) continue;
                const int32_t *col = R->vt + (size_t)m * R->tpad + j0;
                for (int k = 0; k < 8; k++) acc[k] += cm * col[k];
            }
            for (int k = 0; k < 8; k++) if (acc[k] != 0) { int w = j0 + k; *wa = w < 255 ? w : 255; return 2; }
        }
        return 0;
    }
    slowpath++;
    for (int j = 0; j < R->t; j++) if (dot_exact(relc[r], R->v + (size_t)j * n) != 0) { *wa = j < 255 ? j : 255; return 2; }
    return 0;
}

/* per-node status array: -1 never evaluated, 4 viable at an ancestor (re-evaluate),
   3 one-signed on an ancestor cone (0 or 2 here), 0/1/2 known at this node */
static long long ev_full_reval = 0, wit_viable = 0, wit_onesign = 0;
static uint8_t *w1_stack[MAXDEPTH + 1], *w2_stack[MAXDEPTH + 1];
static uint8_t *cw1, *cw2;   /* witness arrays of the node being scanned */
static int *lst_stack[MAXDEPTH + 1], lst_n[MAXDEPTH + 1];   /* relations with status 1 or 2 at each depth */
static int *clst, *clst_n;
static inline int get_status(const rays_t *R, int8_t *st, int r) {
    int s = st[r];
    if (s >= 0 && s <= 2) return s;
    if (s == 4) ev_full_reval++;
    s = (s == 3) ? status_van(R, r, &cw1[r]) : status_full(R, r, &cw1[r], &cw2[r]);
    st[r] = (int8_t)s;
    if (s == 1 || s == 2) clst[(*clst_n)++] = r;
    return s;
}
/* scan subset s: returns 1 if covered (some relation vanishes on the flat); otherwise 0 and
   *cnt = number of viable non-excluded relations, counting stopped once it exceeds limit.
   Known statuses first, then full evaluations, then vanishing tests of inherited one-signed
   relations (only needed when the subset is not abandoned). */
static int scan_subset(const rays_t *R, int8_t *st, int s, int limit, int *cnt_out) {
    int a = subcand_start[s], b = subcand_start[s + 1], cnt = 0;
    for (int p = a; p < b; p++) { int r = subcand[p], x = st[r];
        if (x == 0) return 1;
        if (x == 1 && !forb[r] && ++cnt > limit) { *cnt_out = cnt; return 0; } }
    for (int p = a; p < b; p++) { int r = subcand[p], x = st[r];
        if (x != -1 && x != 4) continue;
        x = get_status(R, st, r);
        if (x == 0) return 1;
        if (x == 1 && !forb[r] && ++cnt > limit) { *cnt_out = cnt; return 0; } }
    for (int p = a; p < b; p++) { int r = subcand[p];
        if (st[r] != 3) continue;
        if (get_status(R, st, r) == 0) return 1; }
    *cnt_out = cnt; return 0;
}

static rays_t dd(const rays_t *R, const int8_t *c, int64_t *s) {
    ddcalls++;
    int t = R->t;
    for (int j = 0; j < t; j++) s[j] = dot_exact(c, R->v + (size_t)j * n);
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
            for (int i = 0; i < n; i++) tmp[i] = (i128)s[p] * R->v[(size_t)q * n + i] - (i128)s[q] * R->v[(size_t)p * n + i];
            for (int i = 0; i < n; i++) { i128 a = tmp[i] < 0 ? -tmp[i] : tmp[i]; i128 b = g; while (b) { i128 tt = a % b; a = b; b = tt; } g = a; }
            for (int i = 0; i < n; i++) {
                i128 x = g > 1 ? tmp[i] / g : tmp[i];
                if (x > ((i128)1 << 60) || x < -((i128)1 << 60)) { fprintf(stderr, "ray overflow\n"); exit(2); }
                w[i] = (int64_t)x;
            }
            ray_norm(w, &out.z[nt]);
            nt++;
        }
    out.t = nt;
    make_fast(&out);
    return out;
}

static int open_nonempty(const rays_t *R) {
    uint32_t sup = 0, full = (n == 32) ? 0xffffffffu : ((1u << n) - 1);
    for (int j = 0; j < R->t; j++) sup |= ~R->z[j];
    return (sup & full) == full;
}

static int path[MAXDEPTH], pathlen = 0;
static int forb_list[1 << 16], nforb = 0;

static void rel_x(int r, int64_t *x) { for (int m = 0; m < n; m++) x[m] = relc[r][m] - (m + 1 < n ? relc[r][m + 1] : 0); }
/* does the flat {x : path relations} contain an integer point with all x_i odd? */
static int odd_realisable(void) {
    int r = pathlen;
    static int64_t A[MAXDEPTH][MAXN], U[MAXN][MAXN];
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
                for (int q = 0; q < n; q++) { U[q][j] -= qq * U[q][p];
                    if (U[q][j] > ((int64_t)1 << 40) || U[q][j] < -((int64_t)1 << 40)) { fprintf(stderr, "odd check overflow\n"); exit(2); } }
                if (A[i][j]) done = 0;
            }
            if (done) break;
        }
        int nz = 0; for (int j = p; j < n; j++) if (A[i][j]) nz = 1;
        if (nz) p++;
    }
    uint32_t basis[32] = {0};
    for (int j = p; j < n; j++) {
        uint32_t v = 0; for (int q = 0; q < n; q++) if (U[q][j] & 1) v |= 1u << q;
        for (int b = n - 1; b >= 0; b--) if (v >> b & 1) { if (basis[b]) v ^= basis[b]; else { basis[b] = v; break; } }
    }
    uint32_t t = (n == 32) ? 0xffffffffu : ((1u << n) - 1);
    for (int b = n - 1; b >= 0; b--) if (t >> b & 1) { if (basis[b]) t ^= basis[b]; else return 0; }
    return t == 0;
}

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

/* resumable runs: idx_path = child index taken at each depth; BUDGET (wall seconds) stops the
   run at a node boundary and prints RESUME <path>; RESUME=<path> restarts exactly there */
static int idx_path[MAXDEPTH];
static int resuming = 0, resume_len = 0, resume_path[MAXDEPTH];
static double budget = 0, wall0 = 0; static long long stopnodes = 0;
static int stopped = 0, stop_len = 0, stop_path[MAXDEPTH];
static double wallnow(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return ts.tv_sec + 1e-9 * ts.tv_nsec; }

/* GUIDE=x1,..,xn (increasing): follow only the region containing this point (positive control) */
static int guided = 0; static int64_t guide_g[MAXN];
static int kprefix_len = 0, kprefix[MAXDEPTH];
static int vanishes_at_guide(int r) { int64_t t = 0; for (int m = 0; m < n; m++) t += (int64_t)relc[r][m] * guide_g[m]; return t == 0; }

static int8_t *st_stack[MAXDEPTH + 1];
static uint8_t *cov_stack[MAXDEPTH + 1];

static void search(rays_t *R, int depth) {
    if (stopped) return;
    if (!knuth && ((budget > 0 && (nodes & 31) == 0 && wallnow() - wall0 > budget) || (stopnodes > 0 && nodes >= stopnodes))) {
        stopped = 1; stop_len = depth; memcpy(stop_path, idx_path, sizeof(int) * depth); return;
    }
    if (resuming && depth == resume_len) resuming = 0;   /* arrived at the resume node */
    if (knuth && kprefix_len > 0 && depth == kprefix_len) { kest_sum = 1; kprod = 1; }
    nodes++;
    if (depth > maxdepth) maxdepth = depth;
    if (R->t > maxrays_seen) maxrays_seen = R->t;
    if (maxnodes > 0 && nodes > maxnodes) return;
    if ((nodes & 0xffff) == 0 && !knuth) {
        fprintf(stderr, "nodes %lld leaves %lld depth %d rays %d maxd %d  %.0fs\n", nodes, leaves, depth, R->t, maxdepth,
                (double)(clock() - t0) / CLOCKS_PER_SEC);
    }
    if (oddcheck && pathlen > 0 && !odd_realisable()) { oddpruned++; if (guided) printf("GUIDE FAIL odd-pruned depth %d\n", depth); return; }
    int8_t *st = st_stack[depth];
    uint8_t *mycov = cov_stack[depth];
    cw1 = w1_stack[depth]; cw2 = w2_stack[depth]; clst = lst_stack[depth]; clst_n = &lst_n[depth];
    int64_t sbuf[1024]; int kmap[1024];
    if (R->t > 1000) { fprintf(stderr, "too many rays\n"); exit(2); }
    /* excluded relations must not vanish on the flat */
    for (int i = 0; i < nforb; i++) if (get_status(R, st, forb_list[i]) == 0) { exclpruned++; if (guided) printf("GUIDE FAIL excl-pruned depth %d\n", depth); return; }
    int best = -1, bestcnt = 1 << 30, found = 0;
    if (earlystop >= 1) {
        for (int s0 = 0; s0 < nsub && !found; s0++) {
            int s = rev ? nsub - 1 - s0 : s0;
            if (mycov[s]) continue;
            int cnt;
            if (scan_subset(R, st, s, earlystop, &cnt)) { mycov[s] = 1; continue; }
            if (cnt <= earlystop) { best = s; bestcnt = cnt; found = 1; }
        }
    }
    if (!found) {
        best = -1; bestcnt = 1 << 30;
        for (int s0 = 0; s0 < nsub; s0++) {
            int s = rev ? nsub - 1 - s0 : s0;
            if (mycov[s]) continue;
            int cnt;
            /* a subset that cannot beat the current best is abandoned early (same choice:
               the first subset in scan order with the fewest viable relations) */
            int lim = (best < 0) ? (1 << 29) : bestcnt - 1;
            if (scan_subset(R, st, s, lim, &cnt)) { mycov[s] = 1; continue; }
            if (cnt < bestcnt) {
                bestcnt = cnt; best = s;
                if (cnt == 0) break;
                /* after an unsuccessful pass 1 every uncovered subset has >= earlystop+1
                   viable relations, so the first one with exactly earlystop+1 is the answer */
                if (earlystop >= 1 && cnt == earlystop + 1) break;
            }
        }
    }
    if (best < 0) { print_leaf(); if (guided) printf("GUIDE LEAF depth %d\n", depth); return; }
    if (bestcnt == 0) { if (guided) printf("GUIDE FAIL dead subset depth %d\n", depth); return; }
    /* children: viable, non-excluded relations of subset best, in order */
    int ch[1024], nch = 0;
    for (int p = subcand_start[best]; p < subcand_start[best + 1]; p++) {
        int r = subcand[p];
        if (st[r] == 1 && !forb[r]) ch[nch++] = r;
    }
    /* prepare child status template: 0 -> 0, 2/3 -> 3, else unknown */
    int8_t *cst = st_stack[depth + 1];
    uint8_t *ccov = cov_stack[depth + 1];
    int lo = 0, hi = nch;
    if (knuth) {
        int surv[1024], ns = 0;
        for (int i = 0; i < nch; i++) {
            rays_t R2 = dd(R, relc[ch[i]], sbuf);
            if (open_nonempty(&R2)) surv[ns++] = i;
            free_rays(&R2);
        }
        if (ns == 0) return;
        int pick;
        if (depth < kprefix_len) {
            pick = kprefix[depth];
            int ok = 0; for (int i = 0; i < ns; i++) if (surv[i] == pick) ok = 1;
            if (!ok) { kest_sum = 0; return; }
        } else {
            kprod *= ns; kest_sum += kprod;
            pick = surv[xr() % ns];
        }
        lo = pick; hi = pick + 1;
    }
    int nf0 = nforb;
    if (guided) {
        int g = -1; for (int i = 0; i < nch; i++) if (vanishes_at_guide(ch[i])) { g = i; break; }
        if (g < 0) { printf("GUIDE FAIL no child contains the point, depth %d\n", depth); return; }
        lo = g; hi = g + 1;
    }
    if (resuming && !knuth) {
        if (resume_path[depth] >= nch) { fprintf(stderr, "bad resume path\n"); exit(3); }
        lo = resume_path[depth];
    }
    if (excl) for (int i = 0; i < lo; i++) { forb[ch[i]] = 1; forb_list[nforb++] = ch[i]; }
    for (int i = lo; i < hi; i++) {
        if (depth == 0 && !knuth && (i % split_b) != split_a) {
            if (excl) { forb[ch[i]] = 1; forb_list[nforb++] = ch[i]; }
            continue;
        }
        int r = ch[i];
        rays_t R2 = dd(R, relc[r], sbuf);
        idx_path[depth] = i;
        if (open_nonempty(&R2)) {
            /* child template; witnesses on kept rays (dot 0 with the new relation) carry over */
            uint8_t *pw1 = w1_stack[depth], *pw2 = w2_stack[depth], *qw1 = w1_stack[depth + 1], *qw2 = w2_stack[depth + 1];
            { int kk = 0; for (int j = 0; j < R->t; j++) kmap[j] = (sbuf[j] == 0) ? kk++ : -1; }
            /* statuses 0,3,4,-1 carry over unchanged; 1 -> 1 or 4, 2 -> 2 or 3 */
            memcpy(cst, st, nrel);
            int *plst = lst_stack[depth], pn = lst_n[depth], *qlst = lst_stack[depth + 1], qn = 0;
            for (int i2 = 0; i2 < pn; i2++) {
                int q = plst[i2], x = st[q];
                if (x == 1) {
                    int a = pw1[q], b = pw2[q];
                    if (a != 255 && b != 255 && sbuf[a] == 0 && sbuf[b] == 0 && kmap[a] < 255 && kmap[b] < 255) { qw1[q] = kmap[a]; qw2[q] = kmap[b]; wit_viable++; qlst[qn++] = q; }
                    else cst[q] = 4;
                } else if (x == 2) {
                    int a = pw1[q];
                    if (a != 255 && sbuf[a] == 0 && kmap[a] < 255) { qw1[q] = kmap[a]; wit_onesign++; qlst[qn++] = q; }
                    else cst[q] = 3;
                } else { fprintf(stderr, "status list corrupt\n"); exit(4); }
            }
            lst_n[depth + 1] = qn;
            memcpy(ccov, mycov, nsub);
            path[pathlen++] = r;
            search(&R2, depth + 1);
            pathlen--;
            cw1 = w1_stack[depth]; cw2 = w2_stack[depth]; clst = lst_stack[depth]; clst_n = &lst_n[depth];
        }
        free_rays(&R2);
        if (excl) { forb[r] = 1; forb_list[nforb++] = r; }
        if (maxnodes > 0 && nodes > maxnodes) break;
        if (stopped) break;
    }
    for (int i = nf0; i < nforb; i++) forb[forb_list[i]] = 0;
    nforb = nf0;
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: ordsearch2 n k o|a [maxnodes]\n"); return 1; }
    n = atoi(argv[1]); K = atoi(argv[2]); oddmode = (argv[3][0] == 'o');
    if (argc > 4) maxnodes = atoll(argv[4]);
    if (getenv("EARLY")) earlystop = atoi(getenv("EARLY"));
    if (getenv("ODDCHECK") && atoi(getenv("ODDCHECK"))) oddcheck = 1;
    if (getenv("REV") && atoi(getenv("REV"))) rev = 1;
    if (getenv("NOEXCL") && atoi(getenv("NOEXCL"))) excl = 0;
    if (getenv("SPLIT")) { if (sscanf(getenv("SPLIT"), "%d/%d", &split_a, &split_b) != 2 || split_b < 1) { fprintf(stderr, "bad SPLIT\n"); return 1; } }
    if (getenv("GUIDE")) {
        const char *q = getenv("GUIDE"); int64_t prev = 0; int m = 0;
        while (*q && m < MAXN) { int64_t x = atoll(q); guide_g[m++] = x - prev; prev = x; while (*q && *q != ',') q++; if (*q == ',') q++; }
        guided = 1;
    }
    if (getenv("BUDGET")) budget = atof(getenv("BUDGET"));
    if (getenv("STOPNODES")) stopnodes = atoll(getenv("STOPNODES"));
    if (getenv("RESUME") && getenv("RESUME")[0]) {
        const char *q = getenv("RESUME");
        if (strcmp(q, "ROOT") != 0) {
            resume_len = 0;
            while (*q) { resume_path[resume_len++] = atoi(q); while (*q && *q != ',') q++; if (*q == ',') q++; }
        }
        resuming = resume_len > 0;
    }
    wall0 = wallnow();
    if (n > MAXN) { fprintf(stderr, "n too large\n"); return 1; }
    enum_relations();
    enum_subsets();
    fprintf(stderr, "n=%d k=%d mode=%s relations=%d subsets=%d early=%d rev=%d oddcheck=%d excl=%d split=%d/%d\n",
            n, K, oddmode ? "odd" : "all", nrel, nsub, earlystop, rev, oddcheck, excl, split_a, split_b);
    forb = calloc(nrel, 1);
    for (int d = 0; d <= MAXDEPTH; d++) { st_stack[d] = malloc(nrel); cov_stack[d] = malloc(nsub); w1_stack[d] = malloc(nrel); w2_stack[d] = malloc(nrel); lst_stack[d] = malloc(sizeof(int) * nrel); lst_n[d] = 0; }
    memset(st_stack[0], -1, nrel);
    memset(cov_stack[0], 0, nsub);
    lst_n[0] = 0;
    rays_t R; R.t = n; R.v = calloc((size_t)n * n, sizeof(int64_t)); R.z = malloc(sizeof(uint32_t) * n);
    for (int i = 0; i < n; i++) { R.v[(size_t)i * n + i] = 1; ray_norm(R.v + (size_t)i * n, &R.z[i]); }
    make_fast(&R);
    t0 = clock();
    if (getenv("KNUTH")) {
        knuth = atoi(getenv("KNUTH"));
        if (getenv("SEED")) rng = strtoull(getenv("SEED"), 0, 10);
        if (getenv("KPREFIX") && getenv("KPREFIX")[0]) {
            const char *q = getenv("KPREFIX");
            while (*q) { kprefix[kprefix_len++] = atoi(q); while (*q && *q != ',') q++; if (*q == ',') q++; }
        }
        double tot = 0, tot2 = 0;
        long long n0 = 0;
        for (int i = 0; i < knuth; i++) {
            kest_sum = 1; kprod = 1;
            memset(st_stack[0], -1, nrel); memset(cov_stack[0], 0, nsub); lst_n[0] = 0;
            n0 = nodes;
            search(&R, 0);
            tot += kest_sum; tot2 += kest_sum * kest_sum;
            (void)n0;
        }
        double mean = tot / knuth, var = tot2 / knuth - mean * mean;
        printf("KNUTH n=%d k=%d samples=%d estimated nodes=%.4g (sd of mean %.3g) time=%.1fs probe-nodes=%lld (%.2f ms/node)\n", n, K, knuth, mean,
               var > 0 ? __builtin_sqrt(var / knuth) : 0.0, (double)(clock() - t0) / CLOCKS_PER_SEC, nodes,
               1000.0 * (double)(clock() - t0) / CLOCKS_PER_SEC / (nodes ? nodes : 1));
        return 0;
    }
    search(&R, 0);
    if (stopped) {
        printf("RESUME ");
        if (stop_len == 0) printf("ROOT");
        for (int i = 0; i < stop_len; i++) printf("%s%d", i ? "," : "", stop_path[i]);
        printf("\n");
    }
    fprintf(stderr, "odd-pruned %lld excl-pruned %lld; status evaluations full %lld (%.1f/node; re-evaluations of ancestor-viable %lld) vanish %lld (%.1f/node) slowpath %lld; inherited by witness: viable %lld one-signed %lld\n",
            oddpruned, exclpruned, ev_full, (double)ev_full / nodes, ev_full_reval, ev_van, (double)ev_van / nodes, slowpath, wit_viable, wit_onesign);
    printf("DONE n=%d k=%d mode=%s nodes=%lld leaves=%lld maxdepth=%d ddcalls=%lld maxrays=%lld time=%.1fs%s\n",
           n, K, oddmode ? "odd" : "all", nodes, leaves, maxdepth, ddcalls, maxrays_seen,
           (double)(clock() - t0) / CLOCKS_PER_SEC, (maxnodes > 0 && nodes > maxnodes) ? " (TRUNCATED)" : stopped ? " (STOPPED, see RESUME)" : "");
    return 0;
}
