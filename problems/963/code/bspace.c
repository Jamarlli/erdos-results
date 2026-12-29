/* bspace.c -- F(5) <= 14 by a search in "D-coordinates" (independent of ordsearch*.c).
 *
 * Claim decided (NTOT = 15): there is no set O of 15 positive odd integers with d(O) <= 5.
 *
 * Reduction (elementary, see NOTES.md "b-space search"): normalise signs so that every element
 * is 1 mod 4 (O'); classes A' = {x = 1 mod 8}, B' = {x = 5 mod 8}; scaling by 3 swaps the
 * classes, so WLOG |A'| >= 8 > F(4) = 7, hence d(A') = 5.  Fix a dissociated D = {b_1..b_5}
 * in A'.  Every x in O' \ D is x = u.b with u in {-1,0,1}^5, |supp u| in {3,5} and
 *   x in A':  sum(u) = 1          (W: 30 vectors of support 3, 10 of support 5)
 *   x in B':  sum(u) in {5, -3}   (V: 1 + 5 + 10 vectors).
 * So O' = D u {u.b : u in S}, S a 10-subset of W u V with |S n W| >= 3, and every 6-subset
 * of the 15 linear forms must carry a {-1,0,1}-combination vanishing at b.
 *
 * Search: candidates are added in increasing index order; the admissible b lie in a flat F
 * (rational subspace of R^5, kept as an integer basis).  After an addition, every new 6-subset
 * must be dependent on F (two equal subset sums of the projected forms); otherwise we branch on
 * its viable relations c (F -> F n c^perp), with sibling exclusion (child i assumes c_1..c_{i-1}
 * do not vanish).  A flat is dead if it lies in a bad hyperplane (D dependent: eps.b = 0;
 * two elements equal; an element zero; an excluded relation) or has no all-odd integer point.
 * A leaf (NTOT forms, all 6-subsets dependent on F, F n Z^5 contains a vector = c(1,1,1,1,1)
 * mod 8 with c odd) is a genuine configuration: a generic such lattice point avoids the finitely
 * many bad hyperplanes not containing F.
 *
 * Symmetry: S_5 permuting coordinates; WLOG S contains candidate 0 (a support-3 W vector) or
 * S misses all support-3 W vectors and contains candidate 30 (a support-5 W vector).
 *
 * Usage: bspace NTOT [minW]      env: GUIDE=b1,..,b5:i1,i2,... follow only the branch of a given
 *        configuration (positive control); MAXNODES=n.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

typedef long long ll;
#define DIM 5
#define MAXEL 16
#define MAXBAD 4096

static int NTOT, MINW = 3;
static int ncand = 0, nW = 0, nW3 = 0;
static int cand[64][DIM];
static int el[MAXEL][DIM], elidx[MAXEL], nel = 0;
static ll fb[DIM][DIM]; static int r = DIM;          /* basis of F */
static ll cons[DIM][DIM]; static int ncons = 0;     /* independent constraints defining F */
static ll bad[MAXBAD][DIM]; static int nbad = 0;
static long long nodes = 0, leaves = 0, maxnodes = -1, deadarith = 0, deadbad = 0;
static int guided = 0; static ll gb[DIM]; static int gsel[64], ngsel = 0;

static ll gcdll(ll a, ll b) { if (a < 0) a = -a; if (b < 0) b = -b; while (b) { ll t = a % b; a = b; b = t; } return a; }
static ll dotv(const ll *a, const int *u) { ll s = 0; for (int i = 0; i < DIM; i++) s += a[i] * u[i]; return s; }
static ll dotll(const ll *a, const ll *b) { ll s = 0; for (int i = 0; i < DIM; i++) s += a[i] * b[i]; return s; }

static void gen_candidates(void) {
    /* W support 3: two +1, one -1 */
    for (int i = 0; i < DIM; i++) for (int j = i + 1; j < DIM; j++) for (int k = 0; k < DIM; k++) {
        if (k == i || k == j) continue;
        int *u = cand[ncand++]; memset(u, 0, sizeof(int) * DIM); u[i] = 1; u[j] = 1; u[k] = -1;
    }
    nW3 = ncand;
    /* W support 5: three +1, two -1 */
    for (int i = 0; i < DIM; i++) for (int j = i + 1; j < DIM; j++) {
        int *u = cand[ncand++]; for (int t = 0; t < DIM; t++) u[t] = 1; u[i] = -1; u[j] = -1;
    }
    nW = ncand;
    /* V: all +1 (sum 5); one +1 four -1 (sum -3); support 3 all -1 (sum -3) */
    { int *u = cand[ncand++]; for (int t = 0; t < DIM; t++) u[t] = 1; }
    for (int i = 0; i < DIM; i++) { int *u = cand[ncand++]; for (int t = 0; t < DIM; t++) u[t] = -1; u[i] = 1; }
    for (int i = 0; i < DIM; i++) for (int j = i + 1; j < DIM; j++) for (int k = j + 1; k < DIM; k++) {
        int *u = cand[ncand++]; memset(u, 0, sizeof(int) * DIM); u[i] = -1; u[j] = -1; u[k] = -1;
    }
}

/* F contained in h^perp ? */
static int inside(const ll *h) { for (int k = 0; k < r; k++) if (dotll(h, fb[k]) != 0) return 0; return 1; }

static int any_bad_inside(void) { for (int i = 0; i < nbad; i++) if (inside(bad[i])) return 1; return 0; }

/* restrict F by c (c not vanishing on F): new basis */
static void restrict_flat(const ll *c) {
    ll a[DIM]; int k0 = -1;
    for (int k = 0; k < r; k++) { a[k] = dotll(c, fb[k]); if (a[k] != 0 && (k0 < 0 || llabs(a[k]) < llabs(a[k0]))) k0 = k; }
    ll nb[DIM][DIM]; int nr = 0;
    for (int k = 0; k < r; k++) {
        if (k == k0) continue;
        ll g = 0;
        for (int i = 0; i < DIM; i++) { nb[nr][i] = a[k0] * fb[k][i] - a[k] * fb[k0][i]; g = gcdll(g, nb[nr][i]); }
        if (g > 1) for (int i = 0; i < DIM; i++) nb[nr][i] /= g;
        for (int i = 0; i < DIM; i++) if (llabs(nb[nr][i]) > (1LL << 40)) { fprintf(stderr, "basis overflow\n"); exit(2); }
        nr++;
    }
    memcpy(fb, nb, sizeof(ll) * DIM * nr); r = nr;
    memcpy(cons[ncons], c, sizeof(ll) * DIM); ncons++;
}

/* Z-basis of {x in Z^5 : cons x = 0} by unimodular column operations */
static int zkernel(ll out[DIM][DIM]) {
    ll A[DIM][DIM], U[DIM][DIM];
    int m = ncons, n = DIM;
    for (int i = 0; i < m; i++) for (int j = 0; j < n; j++) A[i][j] = cons[i][j];
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) U[i][j] = (i == j);
    int p = 0;
    for (int i = 0; i < m && p < n; i++) {
        for (;;) {
            int j0 = -1;
            for (int j = p; j < n; j++) if (A[i][j] != 0 && (j0 < 0 || llabs(A[i][j]) < llabs(A[i][j0]))) j0 = j;
            if (j0 < 0) break;
            for (int t = 0; t < m; t++) { ll x = A[t][p]; A[t][p] = A[t][j0]; A[t][j0] = x; }
            for (int t = 0; t < n; t++) { ll x = U[t][p]; U[t][p] = U[t][j0]; U[t][j0] = x; }
            int done = 1;
            for (int j = p + 1; j < n; j++) if (A[i][j] != 0) {
                ll q = A[i][j] / A[i][p];
                for (int t = 0; t < m; t++) A[t][j] -= q * A[t][p];
                for (int t = 0; t < n; t++) U[t][j] -= q * U[t][p];
                if (A[i][j] != 0) done = 0;
            }
            if (done) break;
        }
        int nz = 0; for (int j = p; j < n; j++) if (A[i][j] != 0) nz = 1;
        if (nz) p++;
    }
    int k = 0;
    for (int j = p; j < n; j++) { for (int t = 0; t < n; t++) out[k][t] = U[t][j]; k++; }
    return k;
}

/* does the lattice spanned by K[0..k-1] contain a vector = c(1,..,1) mod M, c odd?  (M = 2 or 8) */
static int lattice_has_const_odd(ll K[DIM][DIM], int k, int M) {
    int tot = 1; for (int i = 0; i < k; i++) tot *= M;
    for (int code = 0; code < tot; code++) {
        int cf[DIM], x = code; for (int i = 0; i < k; i++) { cf[i] = x % M; x /= M; }
        ll v[DIM]; for (int t = 0; t < DIM; t++) { v[t] = 0; for (int i = 0; i < k; i++) v[t] += cf[i] * (((K[i][t] % M) + M) % M); v[t] %= M; }
        if (v[0] % 2 == 0) continue;
        int ok = 1; for (int t = 1; t < DIM; t++) if (v[t] != v[0]) ok = 0;
        if (ok) return 1;
    }
    return 0;
}

static int arith_ok(int M) {
    ll K[DIM][DIM]; int k = zkernel(K);
    if (k != r) { fprintf(stderr, "kernel rank mismatch %d %d\n", k, r); exit(3); }
    return lattice_has_const_odd(K, k, M);
}

/* projections of elements onto F */
static ll P[MAXEL][DIM];
static void project_all(void) { for (int t = 0; t < nel; t++) for (int k = 0; k < r; k++) P[t][k] = dotv(fb[k], el[t]); }

/* is the 6-subset (mask over element indices) dependent on F ? two equal subset sums */
static int covered(const int *T) {
    ll sums[64][DIM];
    for (int k = 0; k < r; k++) sums[0][k] = 0;
    for (int s = 1; s < 64; s++) {
        int low = __builtin_ctz(s), prev = s & (s - 1);
        for (int k = 0; k < r; k++) sums[s][k] = sums[prev][k] + P[T[low]][k];
    }
    /* hash */
    uint64_t h[64];
    for (int s = 0; s < 64; s++) { uint64_t x = 1469598103934665603ULL; for (int k = 0; k < r; k++) { x ^= (uint64_t)sums[s][k]; x *= 1099511628211ULL; x ^= x >> 29; } h[s] = x; }
    for (int s = 0; s < 64; s++) for (int t = s + 1; t < 64; t++) if (h[s] == h[t]) {
        int eq = 1; for (int k = 0; k < r; k++) if (sums[s][k] != sums[t][k]) eq = 0;
        if (eq) return 1;
    }
    return 0;
}

/* relations of a 6-subset: lambda with even support (4 or 6), first nonzero = +1 */
static int lam[200][6], nlam = 0;
static void gen_lambdas(void) {
    for (int code = 0; code < 729; code++) {
        int l[6], x = code, supp = 0, first = 0;
        for (int i = 0; i < 6; i++) { l[i] = x % 3 - 1; x /= 3; if (l[i]) { supp++; if (!first) first = l[i]; } }
        if (supp != 4 && supp != 6) continue;
        if (first != 1) continue;
        memcpy(lam[nlam++], l, sizeof(int) * 6);
    }
}

/* viable relations of uncovered subset T on F: list of c vectors (deduplicated by restricted functional) */
static int viable(const int *T, ll out[][DIM], int limit) {
    int cnt = 0;
    ll seen[200][DIM]; int nseen = 0;
    if (r < 2) return 0;
    for (int q = 0; q < nlam; q++) {
        ll c[DIM]; for (int i = 0; i < DIM; i++) { c[i] = 0; for (int t = 0; t < 6; t++) c[i] += lam[q][t] * el[T[t]][i]; }
        if (guided) { if (dotll(c, gb) != 0) continue; }
        ll a[DIM]; int nz = 0; ll g = 0;
        for (int k = 0; k < r; k++) { a[k] = dotll(c, fb[k]); if (a[k]) nz = 1; g = gcdll(g, a[k]); }
        if (!nz) continue;                         /* would mean covered */
        /* normalise restricted functional for dedup */
        int sgn = 0; for (int k = 0; k < r; k++) if (a[k]) { sgn = a[k] > 0 ? 1 : -1; break; }
        for (int k = 0; k < r; k++) a[k] = a[k] / g * sgn;
        int dup = 0;
        for (int s = 0; s < nseen && !dup; s++) { int e = 1; for (int k = 0; k < r; k++) if (seen[s][k] != a[k]) e = 0; if (e) dup = 1; }
        if (dup) continue;
        memcpy(seen[nseen++], a, sizeof(ll) * DIM);
        /* test the child flat against bad hyperplanes */
        ll sfb[DIM][DIM]; int sr = r, sn = ncons; memcpy(sfb, fb, sizeof fb);
        restrict_flat(c);
        int ok = !any_bad_inside();
        memcpy(fb, sfb, sizeof fb); r = sr; ncons = sn;
        if (!ok) continue;
        if (out) memcpy(out[cnt], c, sizeof(ll) * DIM);
        cnt++;
        if (cnt > limit) return cnt;
    }
    return cnt;
}

static int nU_stack[64]; static int Ulist[64][4096][6];

static void process(int start, int depth);

static void print_leaf(void) {
    leaves++;
    printf("LEAF dim=%d forms:", r);
    for (int t = 0; t < nel; t++) { printf(" ("); for (int i = 0; i < DIM; i++) printf("%d%s", el[t][i], i < DIM - 1 ? "," : ")"); }
    printf(" flatbasis:");
    for (int k = 0; k < r; k++) { printf(" ["); for (int i = 0; i < DIM; i++) printf("%lld%s", fb[k][i], i < DIM - 1 ? "," : "]"); }
    printf("\n"); fflush(stdout);
}

static void resolve(int depth, int start) {
    nodes++;
    if (maxnodes > 0 && nodes > maxnodes) return;
    int nU = nU_stack[depth];
    if (nU == 0) { process(start, depth); return; }
    /* choose subset with fewest viable relations (early exit at <= 1) */
    int best = -1, bestcnt = 1 << 30;
    for (int u = 0; u < nU; u++) {
        int c = viable(Ulist[depth][u], NULL, bestcnt - 1);
        if (c < bestcnt) { bestcnt = c; best = u; if (c <= 1) break; }
    }
    if (bestcnt == 0) return;
    static ll ch[64][200][DIM];
    int nch = viable(Ulist[depth][best], ch[depth], 1 << 30);
    if (guided && nch > 1) nch = 1;   /* follow only the partition cell containing the guide point */
    int nbad0 = nbad;
    for (int i = 0; i < nch; i++) {
        ll sfb[DIM][DIM]; int sr = r, sn = ncons; memcpy(sfb, fb, sizeof fb);
        restrict_flat(ch[depth][i]);
        int ok = 1;
        if (any_bad_inside()) { ok = 0; deadbad++; }
        if (ok && !arith_ok(2)) { ok = 0; deadarith++; }
        if (ok) {
            project_all();
            int n2 = 0;
            for (int u = 0; u < nU; u++) if (!covered(Ulist[depth][u])) { memcpy(Ulist[depth + 1][n2], Ulist[depth][u], sizeof(int) * 6); n2++; }
            nU_stack[depth + 1] = n2;
            resolve(depth + 1, start);
        }
        memcpy(fb, sfb, sizeof fb); r = sr; ncons = sn; project_all();
        /* exclude this relation for later siblings */
        if (nbad >= MAXBAD) { fprintf(stderr, "bad overflow\n"); exit(4); }
        memcpy(bad[nbad++], ch[depth][i], sizeof(ll) * DIM);
        if (maxnodes > 0 && nodes > maxnodes) break;
    }
    nbad = nbad0;
}

static int countW(void) { int c = 0; for (int t = DIM; t < nel; t++) if (elidx[t] < nW) c++; return c; }

static void process(int start, int depth) {
    if (nel == NTOT) {
        if (arith_ok(8)) print_leaf();
        return;
    }
    int need = NTOT - nel;
    for (int ci = start; ci < ncand; ci++) {
        if (ncand - ci < need) break;
        /* W-count constraint: candidates >= nW are V */
        int w = countW();
        int wleft = (ci < nW) ? nW - ci : 0;
        if (w + wleft < MINW) break;
        if (nel == DIM && !(ci == 0 || ci == nW3)) continue;   /* symmetry */
        if (nel == DIM && ci == nW3) { /* fine: then no support-3 W vectors follow (all indices > nW3) */ }
        if (guided) { int ok = 0; for (int g = 0; g < ngsel; g++) if (gsel[g] == ci) ok = 1; if (!ok) continue; }
        /* add element */
        memcpy(el[nel], cand[ci], sizeof(int) * DIM); elidx[nel] = ci; nel++;
        int nbad0 = nbad;
        ll h[DIM];
        int okb = 1;
        for (int i = 0; i < DIM; i++) h[i] = el[nel - 1][i];
        memcpy(bad[nbad++], h, sizeof h);
        for (int t = 0; t < nel - 1; t++) { for (int i = 0; i < DIM; i++) h[i] = el[nel - 1][i] - el[t][i]; memcpy(bad[nbad++], h, sizeof h); }
        for (int i = nbad0; i < nbad; i++) if (inside(bad[i])) okb = 0;
        if (okb) {
            project_all();
            /* new 6-subsets: element nel-1 with 5 of the previous */
            int n2 = 0, m = nel - 1, idx[5];
            for (int a0 = 0; a0 < m; a0++) for (int a1 = a0 + 1; a1 < m; a1++) for (int a2 = a1 + 1; a2 < m; a2++)
            for (int a3 = a2 + 1; a3 < m; a3++) for (int a4 = a3 + 1; a4 < m; a4++) {
                int T[6] = {a0, a1, a2, a3, a4, m};
                (void)idx;
                if (!covered(T)) { memcpy(Ulist[depth + 1][n2], T, sizeof T); n2++; if (n2 >= 4096) { fprintf(stderr, "U overflow\n"); exit(5); } }
            }
            nU_stack[depth + 1] = n2;
            resolve(depth + 1, ci + 1);
        }
        nbad = nbad0;
        nel--;
        project_all();
        if (maxnodes > 0 && nodes > maxnodes) return;
    }
}

int main(int argc, char **argv) {
    NTOT = atoi(argv[1]); if (argc > 2) MINW = atoi(argv[2]);
    if (getenv("MAXNODES")) maxnodes = atoll(getenv("MAXNODES"));
    gen_candidates(); gen_lambdas();
    if (getenv("GUIDE")) {
        const char *q = getenv("GUIDE"); int i = 0;
        while (*q && *q != ':' && i < DIM) { gb[i++] = atoll(q); while (*q && *q != ',' && *q != ':') q++; if (*q == ',') q++; }
        if (*q == ':') q++;
        while (*q) { gsel[ngsel++] = atoi(q); while (*q && *q != ',') q++; if (*q == ',') q++; }
        guided = 1;
    }
    /* D = e_1..e_5; F = R^5 */
    for (int i = 0; i < DIM; i++) { memset(el[i], 0, sizeof(int) * DIM); el[i][i] = 1; elidx[i] = -1; }
    nel = DIM;
    for (int k = 0; k < DIM; k++) for (int i = 0; i < DIM; i++) fb[k][i] = (k == i);
    r = DIM; ncons = 0;
    /* bad: D dependent */
    for (int code = 1; code < 243; code++) {
        int x = code, first = 0; ll e[DIM];
        for (int i = 0; i < DIM; i++) { e[i] = x % 3 - 1; x /= 3; if (e[i] && !first) first = (int)e[i]; }
        if (first != 1) continue;
        memcpy(bad[nbad++], e, sizeof e);
    }
    fprintf(stderr, "NTOT=%d MINW=%d candidates=%d (W=%d, W3=%d) lambdas=%d guided=%d\n", NTOT, MINW, ncand, nW, nW3, nlam, guided);
    clock_t t0 = clock();
    nU_stack[0] = 0;
    process(0, 0);
    printf("DONE NTOT=%d nodes=%lld leaves=%lld deadbad=%lld deadarith=%lld time=%.1fs%s\n", NTOT, nodes, leaves, deadbad, deadarith,
           (double)(clock() - t0) / CLOCKS_PER_SEC, (maxnodes > 0 && nodes > maxnodes) ? " (TRUNCATED)" : "");
    return 0;
}
