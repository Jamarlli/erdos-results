/* Independent checker for Erdos #934 certificates (written from scratch, no shared code).
 * Method: build the line graph L(G) explicitly and compute its exact diameter by BFS from
 * every vertex of L(G). For distinct edges e, f of G, d_L(e,f) = 1 + min distance between an
 * end of e and an end of f; hence diam L(G) <= t  iff  every two edges of G have ends at
 * distance <= t-1, i.e. G has no two edges "at distance >= t" (HasFarEdges G t fails).
 * Also checks: header "N E", exactly E edges, 0 <= u,v < N, no loops, no repeated edges,
 * max degree <= d, and that G has at least one edge.
 * Usage: linediam FILE d t     -> prints diam L(G) and PASS/FAIL (exit 0 on PASS).
 */
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv) {
    if (argc != 4) { fprintf(stderr, "usage: linediam FILE d t\n"); return 2; }
    FILE *f = fopen(argv[1], "r");
    int d = atoi(argv[2]), t = atoi(argv[3]);
    long N, E;
    if (!f || fscanf(f, "%ld %ld", &N, &E) != 2 || N <= 0 || E <= 0) { puts("FAIL bad header"); return 1; }
    long *eu = malloc(E * sizeof(long)), *ev = malloc(E * sizeof(long));
    long *deg = calloc(N, sizeof(long));
    for (long i = 0; i < E; i++) {
        if (fscanf(f, "%ld %ld", &eu[i], &ev[i]) != 2) { puts("FAIL short file"); return 1; }
        if (eu[i] < 0 || ev[i] < 0 || eu[i] >= N || ev[i] >= N) { puts("FAIL vertex out of range"); return 1; }
        if (eu[i] == ev[i]) { puts("FAIL loop"); return 1; }
        deg[eu[i]]++; deg[ev[i]]++;
    }
    long extra;
    if (fscanf(f, "%ld", &extra) == 1) { puts("FAIL trailing data"); return 1; }
    fclose(f);
    long maxdeg = 0;
    for (long v = 0; v < N; v++) if (deg[v] > maxdeg) maxdeg = deg[v];
    if (maxdeg > d) { printf("FAIL max degree %ld > %d\n", maxdeg, d); return 1; }
    /* incidence lists */
    long *start = calloc(N + 1, sizeof(long)), *pos = calloc(N, sizeof(long));
    for (long v = 0; v < N; v++) start[v + 1] = start[v] + deg[v];
    long *inc = malloc(2 * E * sizeof(long));
    for (long i = 0; i < E; i++) {
        inc[start[eu[i]] + pos[eu[i]]++] = i;
        inc[start[ev[i]] + pos[ev[i]]++] = i;
    }
    /* repeated edges: two incident edges at u with the same other end */
    for (long v = 0; v < N; v++)
        for (long a = start[v]; a < start[v + 1]; a++)
            for (long b = a + 1; b < start[v + 1]; b++) {
                long x = inc[a], y = inc[b];
                long ox = eu[x] == v ? ev[x] : eu[x], oy = eu[y] == v ? ev[y] : eu[y];
                if (ox == oy) { puts("FAIL repeated edge"); return 1; }
            }
    /* BFS in L(G): neighbours of edge i = edges incident to eu[i] or ev[i], other than i */
    int *dist = malloc(E * sizeof(int));
    long *q = malloc(E * sizeof(long));
    int diam = 0;
    long hist[64] = {0};
    for (long s = 0; s < E; s++) {
        for (long i = 0; i < E; i++) dist[i] = -1;
        long h = 0, tl = 0;
        dist[s] = 0; q[tl++] = s;
        while (h < tl) {
            long x = q[h++];
            long ends[2] = {eu[x], ev[x]};
            for (int k = 0; k < 2; k++)
                for (long a = start[ends[k]]; a < start[ends[k] + 1]; a++) {
                    long y = inc[a];
                    if (dist[y] < 0) { dist[y] = dist[x] + 1; q[tl++] = y; }
                }
        }
        if (tl < E) { printf("FAIL line graph disconnected\n"); return 1; }
        for (long i = 0; i < E; i++) {
            if (dist[i] > diam) diam = dist[i];
            if (dist[i] < 64) hist[dist[i]]++;
        }
    }
    printf("N=%ld E=%ld maxdeg=%ld diamL=%d  L-distance histogram (ordered pairs):", N, E, maxdeg, diam);
    for (int k = 0; k <= diam && k < 64; k++) printf(" %d:%ld", k, hist[k]);
    printf("\n");
    if (diam <= t) { printf("PASS diam L(G) = %d <= %d, so h_%d(%d) >= %ld\n", diam, t, t, d, E + 1); return 0; }
    printf("FAIL diam L(G) = %d > %d\n", diam, t);
    return 1;
}
