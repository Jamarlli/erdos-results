/* cyc_odd.c -- odd layer of the cyclic version in Z_m (m even, m <= 128).
 * Candidates: residues x = 1 mod 4 (every antipodal-free set of odd residues can be sign-normalised
 * into 1 + 4Z_m without changing |O| or d(O)), or with ALL=1 every residue in 1..m/2-1 (half system,
 * antipodal-free version of the full problem).  Finds max |O| with no dissociated (k+1)-subset
 * (subset sums mod m).  usage: cyc_odd m k [target]
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
static int m, K, target = 1 << 30, cand[200], nc = 0;
static u128 full;
static int Q[200], nq = 0, best = 0, bestQ[200];
static long long nodes = 0;
static u128 sh(u128 S, int x) { x %= m; if (x < 0) x += m; if (x == 0) return S; return ((S << x) | (S >> (m - x))) & full; }
static int dfs(int start, u128 S, int depth, int k) {
    if (depth == k) return 1;
    for (int i = start; i <= nq - (k - depth); i++) {
        u128 Sx = sh(S, Q[i]);
        if ((S & Sx) == 0 && dfs(i + 1, S | Sx, depth + 1, k)) return 1;
    }
    return 0;
}
static void rec(int start) {
    nodes++;
    if (nq > best) { best = nq; memcpy(bestQ, Q, sizeof(int) * nq); }
    if (best >= target) return;
    for (int t = start; t < nc; t++) {
        if (nq + (nc - t) <= best || best >= target) return;
        int x = cand[t];
        u128 S0 = (u128)1 | sh((u128)1, x);
        if (!dfs(0, S0, 1, K + 1)) { Q[nq++] = x; rec(t + 1); nq--; }
    }
}
int main(int argc, char **argv) {
    m = atoi(argv[1]); K = atoi(argv[2]); if (argc > 3) target = atoi(argv[3]);
    full = (m == 128) ? ~(u128)0 : (((u128)1 << m) - 1);
    int all = getenv("ALL") != NULL;
    if (all) { for (int x = 1; 2 * x < m; x++) cand[nc++] = x; }
    else { for (int x = 1; x < m; x += 4) cand[nc++] = x; }
    rec(0);
    printf("m=%d k=%d %s max=%d nodes=%lld  set=", m, K, all ? "half" : "odd(1 mod 4)", best, nodes);
    for (int i = 0; i < best; i++) printf("%d%s", bestQ[i], i + 1 < best ? "," : "\n");
    return 0;
}
