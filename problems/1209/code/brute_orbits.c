/* Brute-force cross-check for Erdos #1209 (iii.b).
   For every prime p <= PMAX, iterate x_0 = 2, x_{k+1} = x_k^2 mod p^2 until a
   value repeats and count the distinct values: this is r_p = |R_p| directly,
   with no group theory.  Compare with column 6 of the certificate.
   Then, for the primes 2,3,5,7 (modulus M = 4*9*25*49 = 44100), count the n in
   [0,M) such that p^2 does not divide n + 2^(2^k) for any of these p and any
   0 <= k < 200, by direct evaluation, and compare with prod (p^2 - r_p).
   Usage: brute_orbits certificate PMAX */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static unsigned char *seen;

static long orbit_size(long p) {
    uint64_t m = (uint64_t)p * p, x = 2 % m;
    long cnt = 0;
    memset(seen, 0, m);
    while (!seen[x]) { seen[x] = 1; cnt++; x = x * x % m; }
    return cnt;
}

/* 2^(2^k) mod m by repeated squaring */
static uint64_t tower(int k, uint64_t m) {
    uint64_t x = 2 % m;
    for (int i = 0; i < k; i++) x = x * x % m;
    return x;
}

int main(int argc, char **argv) {
    FILE *f = fopen(argv[1], "r");
    long pmax = atol(argv[2]);
    seen = malloc((size_t)pmax * pmax + 1);
    char line[512];
    long p, N, a, T, ordT, r, W, checked = 0, bad = 0, small_r[8] = {0};
    while (fgets(line, sizeof line, f)) {
        if (line[0] == '#') continue;
        sscanf(line, "%ld %ld %ld %ld %ld %ld %ld", &p, &N, &a, &T, &ordT, &r, &W);
        if (p > pmax) break;
        long b = orbit_size(p);
        if (b != r) { printf("MISMATCH p=%ld brute=%ld cert=%ld\n", p, b, r); bad++; }
        if (p <= 7) small_r[p] = b;
        checked++;
    }
    printf("orbit sizes: %ld primes <= %ld checked, %ld mismatches\n", checked, pmax, bad);

    long ps[4] = {2, 3, 5, 7}, M = 44100, good = 0;
    for (long n = 0; n < M; n++) {
        int ok = 1;
        for (int i = 0; i < 4 && ok; i++) {
            uint64_t q = ps[i] * ps[i];
            for (int k = 0; k < 200; k++)
                if ((n + tower(k, q)) % q == 0) { ok = 0; break; }
        }
        good += ok;
    }
    long pred = 1;
    for (int i = 0; i < 4; i++) pred *= ps[i] * ps[i] - small_r[ps[i]];
    printf("CRT count mod 44100: direct=%ld predicted=%ld %s\n", good, pred,
           good == pred ? "OK" : "FAIL");
    return bad != 0 || good != pred;
}
