/* Reviewer's independent checker for data/first_repeat_X1000000.txt.
   tau(n) by trial division over primes <= sqrt(n) (no sieve on n).
   r(m) = least H with tau(m+1..m+H) not pairwise distinct, m in [X,2X).
   Also tests, for every pair n, n+h in (X, 2X+64] with h <= 40 and
   tau(n) = tau(n+h), the identity
     omega(n) - omega(n+h) = delta(a') - delta(a),
   delta(a) = v2(tau(a)) - omega(a), a = squarefull part of n.
   Usage: rev_hist X */
#include <stdio.h>
#include <stdlib.h>

static int primes[2000], np;

static void fac(long n, int *tau, int *om, long *sqf) {
    int t = 1, o = 0; long a = 1;
    for (int i = 0; i < np && (long)primes[i] * primes[i] <= n; i++) {
        int p = primes[i];
        if (n % p == 0) {
            int e = 0; long pe = 1;
            while (n % p == 0) { n /= p; e++; pe *= p; }
            t *= e + 1; o++;
            if (e >= 2) a *= pe;
        }
    }
    if (n > 1) { t *= 2; o++; }
    *tau = t; *om = o; *sqf = a;
}

static int v2(int x) { int v = 0; while (x % 2 == 0) { x /= 2; v++; } return v; }

int main(int argc, char **argv) {
    long X = atol(argv[1]);
    long hi = 2 * X + 64;
    for (int p = 2; (long)p * p <= hi && np < 2000; p++) {
        int ok = 1;
        for (int q = 2; q * q <= p; q++) if (p % q == 0) { ok = 0; break; }
        if (ok) primes[np++] = p;
    }
    long len = hi - X + 1;
    int *tau = malloc(len * sizeof(int)), *om = malloc(len * sizeof(int));
    int *del = malloc(len * sizeof(int));
    for (long n = X; n <= hi; n++) {
        long a; int t, o;
        fac(n, &t, &o, &a);
        tau[n - X] = t; om[n - X] = o;
        int ta, oa; long aa;
        fac(a, &ta, &oa, &aa);
        del[n - X] = v2(ta) - oa;
    }
    long hist[64] = {0};
    for (long m = X; m < 2 * X; m++) {
        int r = 0;
        for (int H = 2; H < 64 && !r; H++) {
            int tn = tau[m + H - X];
            for (int i = 1; i < H; i++)
                if (tau[m + i - X] == tn) { r = H; break; }
        }
        hist[r ? r : 63]++;
    }
    long bad = 0, pairs = 0;
    for (long n = X + 1; n + 40 <= hi; n++)
        for (int h = 1; h <= 40; h++)
            if (tau[n - X] == tau[n + h - X]) {
                pairs++;
                if (om[n - X] - om[n + h - X] != del[n + h - X] - del[n - X]) bad++;
            }
    printf("# reviewer histogram X=%ld\n", X);
    for (int r = 0; r < 64; r++) if (hist[r]) printf("%d %ld\n", r, hist[r]);
    printf("# reduction identity: %ld equal-tau pairs (h<=40), %ld violations\n", pairs, bad);
    return 0;
}
