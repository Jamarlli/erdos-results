/* cyclic_max.c -- C(m,j) = max |Q|, Q subset of Z_m \ {0}, with no (j+1)-subset having distinct
 * subset sums mod m.  Exact branch and bound (elements added in increasing order; Q -> -Q symmetry
 * not used, so the search is plain and easy to trust).  m <= 127 (bitmask of subset sums in 2 words).
 * usage: cyclic_max m j [target]  -- prints max and one extremal set; with target, stops when
 * a set of size >= target is found.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
static int m, J, target = 1 << 30;
static u128 full;
static int Q[200], nq = 0, best = 0, bestQ[200];
static long long nodes = 0;
static u128 sh(u128 S, int x) { return ((S << x) | (S >> (m - x))) & full; }
/* is there a dissociated subset of size k containing x (x already in S0) among Q[0..n-1]? */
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
    if (nq > best) { best = nq; memcpy(bestQ, Q, sizeof(int) * nq); if (best >= target) { return; } }
    for (int x = start; x < m; x++) {
        if (nq + (m - x) <= best || best >= target) return;
        u128 S0 = (u128)1 | sh((u128)1, x);
        if ((S0 & 1) && ((u128)1 & sh((u128)1, x)) ) continue; /* x == 0 mod m impossible here */
        if (!dfs(0, S0, 1, J + 1)) { Q[nq++] = x; rec(x + 1); nq--; }
    }
}
int main(int argc, char **argv) {
    m = atoi(argv[1]); J = atoi(argv[2]); if (argc > 3) target = atoi(argv[3]);
    full = (m == 128) ? ~(u128)0 : (((u128)1 << m) - 1);
    rec(1);
    printf("m=%d j=%d max=%d nodes=%lld  Q=", m, J, best, nodes);
    for (int i = 0; i < best; i++) printf("%d%s", bestQ[i], i + 1 < best ? "," : "\n");
    return 0;
}
