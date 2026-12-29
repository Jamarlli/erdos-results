/* Second independent checker (C, written separately from check_edges.py).
 * Usage: check_pairs EDGEFILE d t
 * Reads "N E" then E edges. Checks simplicity, max degree <= d, and computes for EVERY pair of
 * distinct edges {a,b},{c,e} the endpoint distance min(d(a,c),d(a,e),d(b,c),d(b,e)) from an
 * explicit all-pairs BFS distance matrix; prints the histogram and PASS iff all are <= t-1.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int main(int argc, char **argv) {
    if (argc != 4) { fprintf(stderr, "usage: check_pairs EDGEFILE d t\n"); return 2; }
    FILE *f = fopen(argv[1], "r");
    int d = atoi(argv[2]), t = atoi(argv[3]);
    long N, E;
    if (!f || fscanf(f, "%ld %ld", &N, &E) != 2) { printf("FAIL: header\n"); return 1; }
    int *eu = malloc(sizeof(int) * E), *ev = malloc(sizeof(int) * E);
    int *deg = calloc(N, sizeof(int));
    for (long i = 0; i < E; i++) {
        if (fscanf(f, "%d %d", &eu[i], &ev[i]) != 2) { printf("FAIL: short file\n"); return 1; }
        if (eu[i] < 0 || ev[i] < 0 || eu[i] >= N || ev[i] >= N || eu[i] == ev[i]) { printf("FAIL: bad edge %ld\n", i); return 1; }
        deg[eu[i]]++; deg[ev[i]]++;
    }
    int extra;
    if (fscanf(f, "%d", &extra) == 1) { printf("FAIL: more edges than header says\n"); return 1; }
    fclose(f);
    int maxdeg = 0;
    for (long v = 0; v < N; v++) if (deg[v] > maxdeg) maxdeg = deg[v];
    if (maxdeg > d) { printf("FAIL: max degree %d > %d\n", maxdeg, d); return 1; }
    /* adjacency (CSR) and duplicate check */
    long *off = calloc(N + 1, sizeof(long));
    for (long v = 0; v < N; v++) off[v + 1] = off[v] + deg[v];
    int *nb = malloc(sizeof(int) * 2 * E), *fill = calloc(N, sizeof(int));
    for (long i = 0; i < E; i++) {
        nb[off[eu[i]] + fill[eu[i]]++] = ev[i];
        nb[off[ev[i]] + fill[ev[i]]++] = eu[i];
    }
    for (long v = 0; v < N; v++)
        for (long a = off[v]; a < off[v + 1]; a++)
            for (long b = off[v]; b < a; b++)
                if (nb[a] == nb[b]) { printf("FAIL: repeated edge %ld-%d\n", v, nb[a]); return 1; }
    unsigned char *D = malloc((size_t)N * N);
    int *q = malloc(sizeof(int) * N);
    for (long s = 0; s < N; s++) {
        unsigned char *row = D + (size_t)s * N;
        memset(row, 255, N);
        row[s] = 0; int h = 0, tl = 0; q[tl++] = s;
        while (h < tl) {
            int x = q[h++];
            for (long a = off[x]; a < off[x + 1]; a++) {
                int y = nb[a];
                if (row[y] == 255) { row[y] = row[x] + 1; q[tl++] = y; }
            }
        }
    }
    long hist[256]; memset(hist, 0, sizeof hist);
    int worst = 0;
    for (long i = 0; i < E; i++) {
        const unsigned char *ra = D + (size_t)eu[i] * N, *rb = D + (size_t)ev[i] * N;
        for (long j = i + 1; j < E; j++) {
            int c = eu[j], e = ev[j];
            int m = ra[c];
            if (ra[e] < m) m = ra[e];
            if (rb[c] < m) m = rb[c];
            if (rb[e] < m) m = rb[e];
            hist[m]++;
            if (m > worst) worst = m;
        }
    }
    printf("pairs of distinct edges by endpoint distance:");
    for (int k = 0; k <= worst; k++) printf(" %d:%ld", k, hist[k]);
    printf("\n");
    if (worst > t - 1) { printf("FAIL: some pair of edges at distance %d >= t = %d\n", worst, t); return 1; }
    printf("PASS: N=%ld E=%ld maxdeg=%d, every two edges at distance <= %d, so h_%d(%d) >= %ld\n", N, E, maxdeg, worst, t, d, E + 1);
    return 0;
}
