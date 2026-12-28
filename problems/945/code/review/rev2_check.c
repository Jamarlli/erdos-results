/* Second adversarial review of #945 (v2), written before reading the author's code.
 * tau, omega and the squarefull part are computed with a cofactor sieve over primes
 * (divide out each prime power from a running cofactor), a method different from the
 * author's smallest-prime-factor sieve, the additive divisor sieve of the checker and the
 * trial division of the first review.
 *
 * Usage: rev2_check X CERTFILE
 *  1. recomputes the histogram of r(m), m in [X,2X), and compares it line by line with CERTFILE;
 *  2. for every pair n, n+h in (X, 2X+64] with tau(n) = tau(n+h), 1 <= h < 64, checks the (B3)
 *     reduction: a = sqf(n), a' = sqf(n+h), gcd(a,a') | h, b = n/a and b' = (n+h)/a' squarefree
 *     and coprime to a, a', tau(a')/tau(a) = 2^kappa with omega(b) - omega(b') = kappa,
 *     the CRT class n = n0 + M u and the forms P1(u) = b, P2(u) = b' with determinant h/g;
 *  3. for H = 2..10 prints E_H(X) and the number of windows whose collisions are all outside
 *     Kiral's class (squarefree pair with equal omega), i.e. the windows only the extension sees.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

typedef long long ll;
static ll gcdl(ll a, ll b) { while (b) { ll t = a % b; a = b; b = t; } return a < 0 ? -a : a; }
static int ispow2(ll q) { return q > 0 && (q & (q - 1)) == 0; }
static int lg2(ll q) { int k = 0; while (q > 1) { q >>= 1; k++; } return k; }
static int omega_sqfree_check(ll b, ll a, int *sqfree_ok) {
    /* returns omega(b) by trial division, sets sqfree_ok if b squarefree and gcd(a,b)=1 */
    int w = 0; *sqfree_ok = (gcdl(a, b) == 1);
    for (ll p = 2; p * p <= b; p++) if (b % p == 0) { int e = 0; while (b % p == 0) { b /= p; e++; } w++; if (e > 1) *sqfree_ok = 0; }
    if (b > 1) w++;
    return w;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: rev2_check X CERTFILE\n"); return 2; }
    ll X = atoll(argv[1]);
    const int HM = 64;
    ll lo = X, hi = 2 * X + HM + 1, N = hi - lo + 1;
    ll *rem = malloc(N * sizeof(ll)), *sqf = malloc(N * sizeof(ll));
    int *tau = malloc(N * sizeof(int)), *om = malloc(N * sizeof(int));
    if (!rem || !sqf || !tau || !om) return 3;
    for (ll i = 0; i < N; i++) { rem[i] = lo + i; sqf[i] = 1; tau[i] = 1; om[i] = 0; }
    ll P = (ll)sqrt((double)hi) + 2;
    char *comp = calloc(P + 1, 1);
    for (ll p = 2; p <= P; p++) {
        if (comp[p]) continue;
        for (ll q = p * p; q <= P; q += p) comp[q] = 1;
        ll start = ((lo + p - 1) / p) * p;
        for (ll n = start; n <= hi; n += p) {
            ll i = n - lo; int e = 0; ll pe = 1;
            while (rem[i] % p == 0) { rem[i] /= p; e++; pe *= p; }
            tau[i] *= (e + 1); om[i]++; if (e >= 2) sqf[i] *= pe;
        }
    }
    for (ll i = 0; i < N; i++) if (rem[i] > 1) { tau[i] *= 2; om[i]++; }
    /* sanity: verify the factorisation bookkeeping on a sample by trial division */
    ll bad = 0;
    for (ll i = 0; i < N; i += 997) {
        ll n = lo + i, m = n; int t = 1, w = 0; ll s = 1;
        for (ll p = 2; p * p <= m; p++) if (m % p == 0) { int e = 0; ll pe = 1; while (m % p == 0) { m /= p; e++; pe *= p; } t *= e + 1; w++; if (e >= 2) s *= pe; }
        if (m > 1) { t *= 2; w++; }
        if (t != tau[i] || w != om[i] || s != sqf[i]) bad++;
    }
    printf("sample trial-division cross-check failures: %lld\n", bad);

    /* 1. histogram of r(m) */
    ll hist[41] = {0};
    for (ll m = X; m < 2 * X; m++) {
        int r = 40;
        for (int H = 2; H < 40 && r == 40; H++) {
            int t = tau[m + H - lo];
            for (int i = 1; i < H; i++) if (tau[m + i - lo] == t) { r = H; break; }
        }
        hist[r]++;
    }
    FILE *f = fopen(argv[2], "r");
    if (!f) { perror("cert"); return 4; }
    char line[256]; ll cert[41] = {0}; int seen = 0;
    while (fgets(line, sizeof line, f)) {
        if (line[0] == '#') continue;
        int r; ll c; if (sscanf(line, "%d %lld", &r, &c) == 2 && r >= 0 && r <= 40) { cert[r] = c; seen++; }
    }
    fclose(f);
    int histok = seen > 0;
    for (int r = 0; r <= 40; r++) {
        if (hist[r] || cert[r]) printf("r=%d mine=%lld cert=%lld%s\n", r, hist[r], cert[r], hist[r] == cert[r] ? "" : "  MISMATCH");
        if (hist[r] != cert[r]) histok = 0;
    }
    printf("histogram %s\n", histok ? "MATCHES certificate" : "DOES NOT MATCH");

    /* 2. (B3) reduction identities */
    ll pairs = 0, fail = 0, kiral = 0, nonsqf = 0;
    for (ll n = X + 1; n + HM - 1 <= hi; n++) {
        for (int h = 1; h < HM; h++) {
            if (tau[n - lo] != tau[n + h - lo]) continue;
            pairs++;
            ll a = sqf[n - lo], a2 = sqf[n + h - lo], g = gcdl(a, a2), M = a / g * a2;
            int ok = (h % g == 0);
            ll b = n / a, b2 = (n + h) / a2;
            ok &= (n % a == 0) && ((n + h) % a2 == 0);
            int s1 = 1, s2 = 1, w1, w2, d1, d2;
            int oa = omega_sqfree_check(a, 1, &d1), oa2 = omega_sqfree_check(a2, 1, &d2);
            w1 = om[n - lo] - oa; w2 = om[n + h - lo] - oa2;      /* valid once gcd(a,b)=1 */
            ok &= gcdl(a, b) == 1 && gcdl(a2, b2) == 1;
            if (pairs % 37 == 0) {                                  /* full trial division on a sample */
                int v1 = omega_sqfree_check(b, a, &s1), v2 = omega_sqfree_check(b2, a2, &s2);
                ok &= (v1 == w1) && (v2 == w2);
            }
            ok &= s1 && s2;
            /* tau(a) from tau(n) = tau(a) 2^omega(b) */
            ll tA = tau[n - lo] >> w1, tA2 = tau[n + h - lo] >> w2;
            ok &= ((tA << w1) == tau[n - lo]) && ((tA2 << w2) == tau[n + h - lo]);
            ok &= (tA2 % tA == 0 || tA % tA2 == 0);
            int kappa = tA2 >= tA ? (ispow2(tA2 / tA) && tA2 % tA == 0 ? lg2(tA2 / tA) : 999) : (ispow2(tA / tA2) && tA % tA2 == 0 ? -lg2(tA / tA2) : 999);
            ok &= (kappa != 999) && (w1 - w2 == kappa);
            ll n0 = n % M, u = n / M;
            ll al1 = M / a, be1 = n0 / a, al2 = M / a2, be2 = (n0 + h) / a2;
            ok &= (n0 % a == 0) && ((n0 + h) % a2 == 0);
            ok &= (al1 * u + be1 == b) && (al2 * u + be2 == b2);
            ok &= (al1 * be2 - al2 * be1 == h / g);
            if (!ok) { fail++; if (fail < 10) printf("FAIL n=%lld h=%d a=%lld a'=%lld\n", n, h, a, a2); }
            if (a == 1 && a2 == 1) kiral++; else nonsqf++;
        }
    }
    printf("equal-tau pairs checked (h<%d): %lld, failures %lld; squarefree pairs %lld, other pairs %lld\n", HM, pairs, fail, kiral, nonsqf);

    /* 3. windows that only the extension sees */
    for (int H = 2; H <= 10; H++) {
        ll E = 0, onlyext = 0;
        for (ll m = X; m < 2 * X; m++) {
            int any = 0, kir = 0;
            for (int i = 1; i <= H; i++) for (int j = i + 1; j <= H; j++) {
                ll x = m + i - lo, y = m + j - lo;
                if (tau[x] == tau[y]) { any = 1; if (sqf[x] == 1 && sqf[y] == 1) kir = 1; }
            }
            E += any; if (any && !kir) onlyext++;
        }
        printf("H=%d E_H=%lld windows_with_only_non-squarefree_collisions=%lld\n", H, E, onlyext);
    }
    int allok = histok && fail == 0 && bad == 0;
    printf("%s\n", allok ? "REVIEW2 CHECK OK" : "REVIEW2 CHECK FAILED");
    return allok ? 0 : 1;
}
