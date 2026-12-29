/* Local apex surgery search (Erdos #934).
 * Given a graph G (certificate format "N E" then E lines "u v") with max degree <= d and
 * diam L(G) <= t, look for a matching M of k = floor(d/2) edges, all close to vertex 0,
 * such that G - M + (new vertex z joined to the 2k ends of M) still has diam L <= t.
 * Candidates: k disjoint edges chosen at random among edges with both ends within
 * distance r of vertex 0. Each candidate gets a full check (BFS from every edge,
 * radius t-1, the edges at z first). Writes the first success to OUT.
 * Usage: t5_apex2 IN OUT d t r tries seed
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int N, E, d, t;
static int *eu, *ev;
static int *adj, *deg; /* adjacency with capacity d+? per vertex; z has degree 2k */
static int CAP;
static int *dist, *q;

static unsigned long long s_ = 88172645463325252ULL;
static unsigned long long rnd(void) { s_ ^= s_ << 13; s_ ^= s_ >> 7; s_ ^= s_ << 17; return s_; }

static void build(int n, int m, const int *a, const int *b) {
    memset(deg, 0, sizeof(int) * n);
    for (int i = 0; i < m; i++) {
        adj[a[i] * CAP + deg[a[i]]++] = b[i];
        adj[b[i] * CAP + deg[b[i]]++] = a[i];
    }
}

/* returns 1 if every edge has an end within distance t-1 of {x,y}, for every edge xy */
static int check(int n, int m, const int *a, const int *b, int first) {
    for (int ii = 0; ii < m; ii++) {
        int i = (ii + first) % m; /* start with the edges listed from `first` (the new ones) */
        for (int v = 0; v < n; v++) dist[v] = -1;
        int h = 0, tl = 0;
        dist[a[i]] = 0; q[tl++] = a[i];
        dist[b[i]] = 0; q[tl++] = b[i];
        while (h < tl) {
            int x = q[h++];
            if (dist[x] >= t - 1) continue;
            for (int k = 0; k < deg[x]; k++) { int y = adj[x * CAP + k]; if (dist[y] < 0) { dist[y] = dist[x] + 1; q[tl++] = y; } }
        }
        for (int j = 0; j < m; j++) if (dist[a[j]] < 0 && dist[b[j]] < 0) return 0;
    }
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 8) { fprintf(stderr, "usage: t5_apex2 IN OUT d t r tries seed\n"); return 2; }
    FILE *f = fopen(argv[1], "r");
    if (!f || fscanf(f, "%d %d", &N, &E) != 2) return 2;
    d = atoi(argv[3]); t = atoi(argv[4]);
    int r = atoi(argv[5]); long tries = atol(argv[6]);
    s_ ^= (unsigned long long)atoll(argv[7]) * 0x9E3779B97F4A7C15ULL;
    int k = d / 2;
    CAP = d > 2 * k ? d : 2 * k; if (CAP < 2 * k) CAP = 2 * k;
    eu = malloc(sizeof(int) * (E + 2 * k)); ev = malloc(sizeof(int) * (E + 2 * k));
    for (int i = 0; i < E; i++) if (fscanf(f, "%d %d", &eu[i], &ev[i]) != 2) return 2;
    fclose(f);
    adj = malloc(sizeof(int) * (N + 1) * CAP); deg = malloc(sizeof(int) * (N + 1));
    dist = malloc(sizeof(int) * (N + 1)); q = malloc(sizeof(int) * (N + 1));
    build(N, E, eu, ev);
    /* ball of radius r around vertex 0 */
    for (int v = 0; v < N; v++) dist[v] = -1;
    int h = 0, tl = 0; dist[0] = 0; q[tl++] = 0;
    while (h < tl) { int x = q[h++]; for (int j = 0; j < deg[x]; j++) { int y = adj[x * CAP + j]; if (dist[y] < 0) { dist[y] = dist[x] + 1; q[tl++] = y; } } }
    int *cand = malloc(sizeof(int) * E), nc = 0;
    for (int i = 0; i < E; i++) if (dist[eu[i]] >= 0 && dist[eu[i]] <= r && dist[ev[i]] >= 0 && dist[ev[i]] <= r) cand[nc++] = i;
    /* always include an edge at vertex 0 */
    printf("candidate edges within radius %d: %d\n", r, nc);
    int *na = malloc(sizeof(int) * (E + 2 * k)), *nb = malloc(sizeof(int) * (E + 2 * k));
    int pick[32];
    for (long tr = 0; tr < tries; tr++) {
        int ok;
        int used[64], nu;
        do {
            ok = 1; nu = 0;
            for (int i = 0; i < k && ok; i++) {
                int e = cand[rnd() % nc];
                if (i == 0) { /* first edge at vertex 0 */
                    do e = cand[rnd() % nc]; while (eu[e] != 0 && ev[e] != 0);
                }
                for (int j = 0; j < nu; j++) if (used[j] == eu[e] || used[j] == ev[e]) ok = 0;
                pick[i] = e; used[nu++] = eu[e]; used[nu++] = ev[e];
            }
        } while (!ok);
        /* new graph: edges at z first */
        int m = 0;
        for (int j = 0; j < 2 * k; j++) { na[m] = N; nb[m] = used[j]; m++; }
        for (int i = 0; i < E; i++) {
            int del = 0;
            for (int j = 0; j < k; j++) if (pick[j] == i) del = 1;
            if (!del) { na[m] = eu[i]; nb[m] = ev[i]; m++; }
        }
        build(N + 1, m, na, nb);
        if (check(N + 1, m, na, nb, 0)) {
            printf("SUCCESS after %ld tries: N=%d E=%d deleted", tr + 1, N + 1, m);
            for (int j = 0; j < k; j++) printf(" (%d,%d)", eu[pick[j]], ev[pick[j]]);
            printf("\n");
            FILE *g = fopen(argv[2], "w");
            fprintf(g, "%d %d\n", N + 1, m);
            for (int i = 0; i < m; i++) fprintf(g, "%d %d\n", na[i], nb[i]);
            fclose(g);
            return 0;
        }
    }
    printf("no success in %ld tries\n", tries);
    return 1;
}
