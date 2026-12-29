/* Hill-climbing search for Cayley graphs Cay(G,S), |S| = d, whose line graph
 * has diameter <= t, i.e. for every two edges some endpoints are at distance <= t-1.
 * Usage: caysearch TABLE.grp d t seconds seed
 * TABLE.grp: int32 n, then n*n int32 multiplication table (g*h at g*n+h), identity = element 0 not assumed.
 * Prints "FOUND n d t : s1 s2 ... sd" (element indices) for each valid S found (at most one per run),
 * and "BEST score" at the end.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static int n, d, t, R;
static int *T, *inv, e_id;
static int *dist, *queue;
static unsigned long long rng_s;
static unsigned long long rnd(void) { rng_s ^= rng_s << 13; rng_s ^= rng_s >> 7; rng_s ^= rng_s << 17; return rng_s; }

/* S as list of d elements; slots: involutions (1 elem) or pairs (s, s^-1) */
static int S[64];

static long score(const int *Sx, long cap) {
    long bad = 0;
    for (int i = 0; i < d; i++) {
        int s = Sx[i];
        int si = inv[s];
        int skip = 0;
        for (int j = 0; j < i; j++) if (Sx[j] == si) { skip = 1; break; }
        if (skip) continue;
        for (int v = 0; v < n; v++) dist[v] = -1;
        int qh = 0, qt = 0;
        dist[e_id] = 0; queue[qt++] = e_id;
        if (dist[s] < 0) { dist[s] = 0; queue[qt++] = s; }
        while (qh < qt) {
            int x = queue[qh++];
            if (dist[x] >= R) continue;
            for (int k = 0; k < d; k++) {
                int y = T[x * n + Sx[k]];
                if (dist[y] < 0) { dist[y] = dist[x] + 1; queue[qt++] = y; }
            }
        }
        /* bad edges: both endpoints unreached within R = t-1 */
        for (int x = 0; x < n; x++) if (dist[x] < 0) {
            for (int k = 0; k < d; k++) { int y = T[x * n + Sx[k]]; if (dist[y] < 0) bad++; }
        }
        if (bad > cap) return bad;
    }
    return bad;
}

int main(int argc, char **argv) {
    if (argc < 6) { fprintf(stderr, "usage\n"); return 2; }
    FILE *f = fopen(argv[1], "rb");
    if (!f || fread(&n, 4, 1, f) != 1) { fprintf(stderr, "read\n"); return 2; }
    T = malloc(sizeof(int) * (size_t)n * n);
    if (fread(T, 4, (size_t)n * n, f) != (size_t)n * n) { fprintf(stderr, "read2\n"); return 2; }
    fclose(f);
    d = atoi(argv[2]); t = atoi(argv[3]); R = t - 1;
    double secs = atof(argv[4]);
    rng_s = 88172645463325252ULL ^ (unsigned long long)atoll(argv[5]) * 0x9E3779B97F4A7C15ULL;
    inv = malloc(sizeof(int) * n); dist = malloc(sizeof(int) * n); queue = malloc(sizeof(int) * n);
    /* identity: x with x*x = x */
    e_id = -1;
    for (int x = 0; x < n; x++) if (T[x * n + x] == x) { e_id = x; break; }
    for (int x = 0; x < n; x++) for (int y = 0; y < n; y++) if (T[x * n + y] == e_id) { inv[x] = y; break; }
    int *invols = malloc(sizeof(int) * n), ni = 0;
    int *others = malloc(sizeof(int) * n), no = 0;
    for (int x = 0; x < n; x++) { if (x == e_id) continue; if (inv[x] == x) invols[ni++] = x; else others[no++] = x; }
    long best = 1L << 60;
    clock_t c0 = clock();
    int found = 0;
    while ((double)(clock() - c0) / CLOCKS_PER_SEC < secs && !found) {
        /* choose number of involutions with right parity */
        int maxi = ni < d ? ni : d;
        int opts[64], no_opts = 0;
        for (int i = d % 2; i <= maxi; i += 2) if ((d - i) / 2 <= no / 2) opts[no_opts++] = i;
        if (!no_opts) { printf("NOSET\n"); return 0; }
        int ninv = opts[rnd() % no_opts];
        /* build random S */
        int cur[64];
        int ok;
        do {
            ok = 1;
            for (int i = 0; i < ninv; i++) cur[i] = invols[rnd() % ni];
            for (int i = 0; i < (d - ninv) / 2; i++) { int s = others[rnd() % no]; cur[ninv + 2 * i] = s; cur[ninv + 2 * i + 1] = inv[s]; }
            for (int i = 0; i < d && ok; i++) for (int j = 0; j < i; j++) if (cur[i] == cur[j]) { ok = 0; break; }
        } while (!ok);
        long sc = score(cur, 1L << 60);
        int stall = 0;
        while (sc > 0 && stall < 400) {
            int nw[64]; memcpy(nw, cur, sizeof(int) * d);
            int nslots = ninv + (d - ninv) / 2;
            int sl = rnd() % nslots;
            if (sl < ninv) nw[sl] = invols[rnd() % ni];
            else { int i = sl - ninv; int s = others[rnd() % no]; nw[ninv + 2 * i] = s; nw[ninv + 2 * i + 1] = inv[s]; }
            ok = 1;
            for (int i = 0; i < d && ok; i++) for (int j = 0; j < i; j++) if (nw[i] == nw[j]) { ok = 0; break; }
            if (!ok) continue;
            long s2 = score(nw, sc);
            if (s2 <= sc) { if (s2 < sc) stall = 0; else stall++; memcpy(cur, nw, sizeof(int) * d); sc = s2; }
            else stall++;
        }
        if (sc < best) best = sc;
        if (sc == 0) {
            printf("FOUND %d %d %d :", n, d, t);
            for (int i = 0; i < d; i++) printf(" %d", cur[i]);
            printf("\n"); fflush(stdout); found = 1;
        }
    }
    printf("BEST %ld\n", best);
    return 0;
}
