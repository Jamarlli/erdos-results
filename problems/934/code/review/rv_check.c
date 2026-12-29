/* Independent reviewer checker for Erdos #934 certificates.
   Usage: rv_check FILE d t
   FILE: first line "N E", then E lines "u v" (0-based).
   Checks: 0<=u,v<N, u!=v, no repeated edge, exactly E edges, max degree <= d.
   Computes all-pairs distances by BFS (255 = unreachable) and, for EVERY unordered
   pair of edges {uv, wx} (including equal ones), the minimum of the four endpoint
   distances. HasFarEdges G t  <=>  some pair has min >= t.  Prints the histogram of
   that minimum and PASS iff max over pairs <= t-1. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "usage\n"); return 2; }
  FILE *f = fopen(argv[1], "r"); int d = atoi(argv[2]), t = atoi(argv[3]);
  int N, E; if (fscanf(f, "%d %d", &N, &E) != 2) return 2;
  int *eu = malloc(E * sizeof(int)), *ev = malloc(E * sizeof(int));
  int *deg = calloc(N, sizeof(int));
  unsigned char *adj = calloc((size_t)N * N, 1);
  int cnt = 0, u, v;
  while (fscanf(f, "%d %d", &u, &v) == 2) {
    if (cnt >= E) { printf("FAIL more than E edges\n"); return 1; }
    if (u < 0 || v < 0 || u >= N || v >= N || u == v) { printf("FAIL bad edge %d %d\n", u, v); return 1; }
    if (adj[(size_t)u * N + v]) { printf("FAIL repeated edge %d %d\n", u, v); return 1; }
    adj[(size_t)u * N + v] = adj[(size_t)v * N + u] = 1;
    eu[cnt] = u; ev[cnt] = v; cnt++; deg[u]++; deg[v]++;
  }
  if (cnt != E) { printf("FAIL edge count %d != %d\n", cnt, E); return 1; }
  int maxdeg = 0, mindeg = 1 << 30;
  for (int i = 0; i < N; i++) { if (deg[i] > maxdeg) maxdeg = deg[i]; if (deg[i] < mindeg) mindeg = deg[i]; }
  printf("N=%d E=%d mindeg=%d maxdeg=%d\n", N, E, mindeg, maxdeg);
  if (maxdeg > d) { printf("FAIL maxdeg > d\n"); return 1; }
  /* adjacency lists */
  int *start = calloc(N + 1, sizeof(int)), *nb = malloc(2 * E * sizeof(int)), *pos = calloc(N, sizeof(int));
  for (int i = 0; i < N; i++) start[i + 1] = start[i] + deg[i];
  for (int i = 0; i < E; i++) { nb[start[eu[i]] + pos[eu[i]]++] = ev[i]; nb[start[ev[i]] + pos[ev[i]]++] = eu[i]; }
  unsigned char *D = malloc((size_t)N * N); memset(D, 255, (size_t)N * N);
  int *q = malloc(N * sizeof(int));
  for (int s = 0; s < N; s++) {
    unsigned char *Ds = D + (size_t)s * N; int h = 0, tl = 0; Ds[s] = 0; q[tl++] = s;
    while (h < tl) { int x = q[h++]; for (int j = start[x]; j < start[x + 1]; j++) { int y = nb[j]; if (Ds[y] == 255) { Ds[y] = Ds[x] + 1; q[tl++] = y; } } }
  }
  long long hist[256]; memset(hist, 0, sizeof hist); int worst = 0;
  long long far = 0;
  for (int i = 0; i < E; i++) {
    unsigned char *Da = D + (size_t)eu[i] * N, *Db = D + (size_t)ev[i] * N;
    for (int j = i; j < E; j++) {
      int m = Da[eu[j]]; if (Da[ev[j]] < m) m = Da[ev[j]]; if (Db[eu[j]] < m) m = Db[eu[j]]; if (Db[ev[j]] < m) m = Db[ev[j]];
      hist[m]++; if (m > worst) worst = m; if (m >= t) far++;
    }
  }
  printf("unordered pairs (incl. equal) histogram of min endpoint distance:");
  for (int k = 0; k < 256; k++) if (hist[k]) printf(" %d:%lld", k, hist[k]);
  printf("\nmax=%d pairs_with_min>=t: %lld\n", worst, far);
  if (worst <= t - 1) { printf("PASS: no two edges at distance >= %d, so h_%d(%d) >= %d\n", t, t, d, E + 1); return 0; }
  printf("FAIL: HasFarEdges G %d holds\n", t); return 1;
}
