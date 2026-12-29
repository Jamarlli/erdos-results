/* Propagate MOLS lower bounds through MacNeish products and Wilson's constructions.
 * usage: propagate inputs.txt LIMIT MODE [TRIPLE] > out.txt
 *   inputs.txt: lines "n value" (value = proven lower bound on N(n); -1 = infinity), 0 <= n < LIMIT
 *   MODE 0: P, C1, C2 only.  MODE 1: also C3, C4, C6 (conservative hole conditions).
 *   TRIPLE 1: also T (Dukes-Ling 2014, Thm 2.2).
 * Orders are processed in increasing order, so every input of order v is already final.
 * Output lines: "v old new TYPE params..." for every v whose bound increases.
 *   P a b        v = a*b,            min(N(a), N(b))
 *   C1 m q r     v = mq+r, 0<=r<=q,  min(N(q)-1, N(m), N(m+1), N(r))              Wilson 1974 Thm 2.3
 *   C2 m q r s   v = mq+r+s, 0<=r<=s<=q, min(N(q)-2, N(m), N(m+1), N(m+2), N(r), N(s))  Wilson Thm 2.4
 *   C3 m q r     v = mq+r, r>=1,     min(N(q)-r, N(m), N(m+1), N(m+r)), + r disjoint blocks in TD(K+2,m+r)
 *   C6 m q r     q prime power, v = mq+r, 0<=r<=q+1, min(q-1-r, N(m), N(m+1), N(m+2))
 *   T a b c      v = abc, 2<=a<=b<=c,  min(N(a)+1, N(b), N(c))                     Dukes-Ling 2014 Thm 2.2
 *   C4 m q r s y v = mq+r+s, 1<=s<=q-1, min(N(q)-r-1,N(s),N(m),N(m+1),N(m+2),N(m+y)), y in {r,r+1}
 */
#include <stdio.h>
#include <stdlib.h>
#define INF 1000000000
static long N[20001];
static int ispp[20001];

static long mn(long a, long b) { return a < b ? a : b; }

static int prime_power(int n) {
    if (n < 2) return 0;
    for (int p = 2; p * p <= n; p++)
        if (n % p == 0) { while (n % p == 0) n /= p; return n == 1; }
    return 1;
}

static int holes_ok(long K, int n, int h) {
    long k = K + 2;
    if (h <= 1) return 1;
    if (N[n] >= K + 1 && h <= n) return 1;
    return (long)(h - 1) * (k * (n - 1) + 1) < (long)n * n;
}

int main(int argc, char **argv) {
    if (argc < 4) return 1;
    int L = atoi(argv[2]), mode = atoi(argv[3]), triple = argc > 4 ? atoi(argv[4]) : 0;
    FILE *f = fopen(argv[1], "r");
    int n; long val;
    for (int i = 0; i < L; i++) N[i] = 0;
    while (fscanf(f, "%d %ld", &n, &val) == 2)
        if (n < L) N[n] = (val < 0 ? INF : val);
    fclose(f);
    for (int i = 0; i < L; i++) ispp[i] = prime_power(i);
    for (int v = 2; v < L; v++) {
        long best = N[v];
        char wit[128] = "";
        for (int a = 2; a * a <= v; a++)
            if (v % a == 0) {
                long x = mn(N[a], N[v / a]);
                if (x > best) { best = x; snprintf(wit, sizeof wit, "P %d %d", a, v / a); }
            }
        if (triple)
            for (int a = 2; a * a * a <= v; a++)
                for (int b = a; v % a == 0 && a * b * b <= v; b++)
                    if ((v / a) % b == 0) {
                        int c = v / a / b;
                        long x = mn(N[a] + 1, mn(N[b], N[c]));
                        if (x > best) { best = x; snprintf(wit, sizeof wit, "T %d %d %d", a, b, c); }
                    }
        for (int q = 2; q < v; q++) {
            if (N[q] - 1 <= best) continue;
            for (int m = 1; m * q <= v; m++) {
                int r = v - m * q;
                if (r <= q) {
                    long x = mn(mn(N[q] - 1, N[m]), mn(N[m + 1], N[r]));
                    if (x > best) { best = x; snprintf(wit, sizeof wit, "C1 %d %d %d", m, q, r); }
                }
                if (N[q] - 2 > best && r <= 2 * q) {
                    long base = mn(mn(N[q] - 2, N[m]), mn(N[m + 1], N[m + 2]));
                    if (base <= best) continue;
                    for (int rr = 0; rr <= q && 2 * rr <= r; rr++) {
                        int s = r - rr;
                        if (s > q) continue;
                        long x = mn(base, mn(N[rr], N[s]));
                        if (x > best) { best = x; snprintf(wit, sizeof wit, "C2 %d %d %d %d", m, q, rr, s); }
                    }
                }
            }
        }
        if (mode == 1) {
            for (int q = 2; q < v; q++)
                for (int m = 1; m * q <= v; m++) {
                    int r = v - m * q;
                    if (r >= 1 && N[q] - r > best && m + r < v) {
                        long x = mn(mn(N[q] - r, N[m]), mn(N[m + 1], N[m + r]));
                        if (x > best && holes_ok(x, m + r, r)) { best = x; snprintf(wit, sizeof wit, "C3 %d %d %d", m, q, r); }
                    }
                    if (ispp[q] && r <= q + 1 && m + 2 < v) {
                        long x = mn(mn((long)q - 1 - r, N[m]), mn(N[m + 1], N[m + 2]));
                        if (x > best) { best = x; snprintf(wit, sizeof wit, "C6 %d %d %d", m, q, r); }
                    }
                    for (int rr = 1; rr < r && N[q] - rr - 1 > best; rr++) {
                        int s = r - rr;
                        if (s < 1 || s > q - 1 || N[q] - rr - 1 <= best) continue;
                        long base = mn(mn(N[q] - rr - 1, N[s]), mn(N[m], mn(N[m + 1], N[m + 2])));
                        if (base <= best) continue;
                        for (int y = rr; y <= rr + 1; y++) {
                            if (m + y >= v) continue;
                            long x = mn(base, N[m + y]);
                            if (x > best && holes_ok(x, m + y, y)) { best = x; snprintf(wit, sizeof wit, "C4 %d %d %d %d %d", m, q, rr, s, y); }
                        }
                    }
                }
        }
        if (best > N[v]) {
            printf("%d %ld %ld %s\n", v, N[v], best, wit);
            N[v] = best;
        }
    }
    return 0;
}
