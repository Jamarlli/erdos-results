/* Second adversarial review, #1209 Theorem A.
   Recompute r_p = |{2^(2^k) mod p^2 : k >= 0}| for every prime p <= B, from scratch,
   and compare with the certificate line "p N a T ordT r W".
   Method: N = ord_{p^2}(2) by minimal-order reduction from the exponent p(p-1);
   a = v2(N), T = N/2^a; L = ord_T(2) by minimal-order reduction from an exponent E
   with 2^E = 1 mod T, E = lcm over l^e || T of l^(e-1)(l-1).
   r = a + L (L = 1 if T = 1), r_2 = 2.
   Independent brute force: iterate x -> x^2 mod p^2 from x = 2 (Brent's cycle
   detection gives tail mu and cycle lambda; r = mu + lambda) for every p <= BR and for
   every larger p whose claimed r is <= RMAX.
   Output: "p r" for each prime to stdout-file, summary to stderr. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64;
typedef unsigned __int128 u128;

static u64 mulmod(u64 a, u64 b, u64 m) { return (u64)((u128)a * b % m); }
static u64 powmod(u64 b, u64 e, u64 m) {
  u64 r = 1 % m; b %= m;
  while (e) { if (e & 1) r = mulmod(r, b, m); b = mulmod(b, b, m); e >>= 1; }
  return r;
}
static u64 gcd(u64 a, u64 b) { while (b) { u64 t = a % b; a = b; b = t; } return a; }

static int *spf; static int B;

/* factor x (x <= B*B possible only via known pieces); here we factor numbers <= B */
static int factor_small(u64 x, u64 *pr, int *ex) {
  int n = 0;
  while (x > 1) {
    u64 s = spf[x]; int e = 0;
    while (x % s == 0) { x /= s; e++; }
    pr[n] = s; ex[n] = e; n++;
  }
  return n;
}
/* add prime power to a factor list (merge) */
static void addf(u64 *pr, int *ex, int *n, u64 s, int e) {
  for (int i = 0; i < *n; i++) if (pr[i] == s) { ex[i] += e; return; }
  pr[*n] = s; ex[*n] = e; (*n)++;
}
/* minimal order of 2 mod m given exponent E with known factorization */
static u64 minorder(u64 m, u64 E, u64 *pr, int *ex, int n) {
  if (m == 1) return 1;
  if (powmod(2, E, m) != 1) { fprintf(stderr, "bad exponent\n"); exit(1); }
  for (int i = 0; i < n; i++)
    for (int j = 0; j < ex[i]; j++) {
      if (E % pr[i] == 0 && powmod(2, E / pr[i], m) == 1) E /= pr[i]; else break;
    }
  return E;
}

/* Brent cycle detection on x -> x^2 mod M starting at 2; returns mu + lambda */
static u64 brent(u64 M) {
  u64 power = 1, lam = 1, tort = 2 % M, hare = mulmod(tort, tort, M);
  while (tort != hare) {
    if (power == lam) { tort = hare; power <<= 1; lam = 0; }
    hare = mulmod(hare, hare, M); lam++;
  }
  u64 mu = 0; tort = 2 % M; hare = 2 % M;
  for (u64 i = 0; i < lam; i++) hare = mulmod(hare, hare, M);
  while (tort != hare) { tort = mulmod(tort, tort, M); hare = mulmod(hare, hare, M); mu++; }
  return mu + lam;
}

int main(int argc, char **argv) {
  if (argc < 6) { fprintf(stderr, "usage: cert B BR RMAX out\n"); return 2; }
  FILE *cf = fopen(argv[1], "r"); B = atoi(argv[2]); u64 BR = atoll(argv[3]);
  u64 RMAX = atoll(argv[4]); FILE *out = fopen(argv[5], "w");
  spf = calloc(B + 1, sizeof(int));
  for (int i = 2; i <= B; i++) if (!spf[i]) for (int j = i; j <= B; j += i) if (!spf[j]) spf[j] = i;
  char line[512]; long nprimes = 0, mism = 0, brute = 0, brute_bad = 0;
  int next_p = 2; long wief = 0;
  while (fgets(line, sizeof line, cf)) {
    if (line[0] == '#') continue;
    u64 p, cN, ca, cT, cL, cr; int cW;
    if (sscanf(line, "%llu %llu %llu %llu %llu %llu %d", &p, &cN, &ca, &cT, &cL, &cr, &cW) != 7) { fprintf(stderr, "parse\n"); return 1; }
    /* completeness/order: p must be the next prime */
    while (next_p <= B && spf[next_p] != next_p) next_p++;
    if ((int)p != next_p) { fprintf(stderr, "prime list mismatch at %llu (expected %d)\n", p, next_p); return 1; }
    next_p++;
    nprimes++;
    u64 r, N = 0, a = 0, T = 0, L = 0; int W = 0;
    if (p == 2) { r = 2; }
    else {
      u64 M = p * p;
      u64 pr[64]; int ex[64]; int n = factor_small(p - 1, pr, ex);
      addf(pr, ex, &n, p, 1);
      N = minorder(M, p * (p - 1), pr, ex, n);
      W = (powmod(2, p - 1, M) == 1);
      u64 t = N; a = 0; while (!(t & 1)) { t >>= 1; a++; } T = t;
      /* factor T: T | p(p-1) */
      u64 tp[64]; int te[64]; int tn = 0; u64 tt = T;
      if (tt % p == 0) { int e = 0; while (tt % p == 0) { tt /= p; e++; } tp[tn] = p; te[tn] = e; tn++; }
      if (tt > 1) { u64 q[64]; int qe[64]; int qn = factor_small(tt, q, qe); for (int i = 0; i < qn; i++) { tp[tn] = q[i]; te[tn] = qe[i]; tn++; } }
      /* exponent E = lcm l^(e-1)(l-1), with its factorization */
      u64 E = 1; u64 epr[128]; int eex[128]; int en = 0;
      for (int i = 0; i < tn; i++) {
        u64 l = tp[i]; u64 phi = l - 1; for (int j = 1; j < te[i]; j++) phi *= l;
        E = E / gcd(E, phi) * phi;
        if (te[i] > 1) addf(epr, eex, &en, l, te[i] - 1);
        u64 f[64]; int fe[64]; int fn = factor_small(l - 1, f, fe);
        for (int j = 0; j < fn; j++) addf(epr, eex, &en, f[j], fe[j]);
      }
      L = (T == 1) ? 1 : minorder(T, E, epr, eex, en);
      r = a + L;
    }
    if (p != 2 && (cN != N || ca != a || cT != T || cL != L || cW != W)) { mism++; if (mism < 10) fprintf(stderr, "field mismatch p=%llu\n", p); }
    if (cr != r) { mism++; if (mism < 10) fprintf(stderr, "r mismatch p=%llu cert=%llu mine=%llu\n", p, cr, r); }
    if (W) wief++;
    if (p <= BR || r <= RMAX) {
      u64 b = brent(p * p); brute++;
      if (b != r) { brute_bad++; fprintf(stderr, "BRUTE mismatch p=%llu brute=%llu formula=%llu\n", p, b, r); }
    }
    fprintf(out, "%llu %llu\n", p, r);
  }
  while (next_p <= B && spf[next_p] != next_p) next_p++;
  if (next_p <= B) { fprintf(stderr, "certificate incomplete: missing %d\n", next_p); return 1; }
  fprintf(stderr, "primes=%ld mismatches=%ld wieferich=%ld brute_checked=%ld brute_mismatch=%ld\n", nprimes, mism, wief, brute, brute_bad);
  fclose(out);
  return (mism || brute_bad) ? 1 : 0;
}
