/* Reviewer's independent search: print every x in [x0,x1] such that
   P_k(x)+1 = x(x+1)...(x+k-1)+1 is a square (0 included) modulo each of NP primes p >= 6007.
   Written from the statement only. Usage: rsieve k x0 x1
   Bitset per prime over r = x mod p, stored with a 128-bit wrap so 64 bits can be read at any r. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define NP 64
#define NDENSE 12
#define NB 4096            /* words per chunk: 64*NB consecutive x */

static uint32_t pr[NP];
static uint64_t *bits[NP];

static int isprime(uint32_t n) {
    if (n < 2) return 0;
    for (uint32_t d = 2; d * d <= n; d++) if (n % d == 0) return 0;
    return 1;
}
static inline uint64_t ext(int i, uint32_t r) {
    const uint64_t *b = bits[i];
    uint32_t q = r >> 6, s = r & 63;
    return s ? (b[q] >> s) | (b[q + 1] << (64 - s)) : b[q];
}

int main(int argc, char **argv) {
    if (argc != 4) { fprintf(stderr, "usage: rsieve k x0 x1\n"); return 2; }
    int k = atoi(argv[1]);
    uint64_t x0 = strtoull(argv[2], 0, 10), x1 = strtoull(argv[3], 0, 10);
    int n = 0;
    for (uint32_t p = 6007; n < NP; p++) if (isprime(p)) pr[n++] = p;
    for (int i = 0; i < NP; i++) {
        uint32_t p = pr[i];
        char *sq = calloc(p, 1);
        for (uint64_t t = 0; t < p; t++) sq[(t * t) % p] = 1;
        uint32_t nw = (p + 128) / 64 + 2;
        bits[i] = calloc(nw, 8);
        for (uint32_t r = 0; r < p + 128; r++) {
            uint64_t v = 1, rr = r % p;
            for (int j = 0; j < k; j++) v = v * ((rr + j) % p) % p;
            v = (v + 1) % p;
            if (sq[v]) bits[i][r >> 6] |= 1ULL << (r & 63);
        }
        free(sq);
    }
    static uint64_t w[NB];
    static uint32_t nz[NB];
    uint64_t surv = 0;
    for (uint64_t c = x0; c <= x1; c += 64ULL * NB) {
        for (int b = 0; b < NB; b++) w[b] = ~0ULL;
        for (int i = 0; i < NDENSE; i++) {
            uint32_t p = pr[i], r = c % p;
            for (int b = 0; b < NB; b++) {
                w[b] &= ext(i, r);
                r += 64; if (r >= p) r -= p;
            }
        }
        int cnt = 0;
        for (int b = 0; b < NB; b++) if (w[b]) nz[cnt++] = b;
        for (int i = NDENSE; i < NP && cnt; i++) {
            uint32_t p = pr[i], r0 = c % p;
            int c2 = 0;
            for (int t = 0; t < cnt; t++) {
                uint32_t b = nz[t];
                uint32_t r = (uint32_t)((r0 + 64ULL * b) % p);
                w[b] &= ext(i, r);
                if (w[b]) nz[c2++] = b;
            }
            cnt = c2;
        }
        for (int t = 0; t < cnt; t++) {
            uint32_t b = nz[t];
            for (int s = 0; s < 64; s++) if (w[b] >> s & 1) {
                uint64_t x = c + 64ULL * b + s;
                if (x >= x0 && x <= x1) { printf("%llu\n", (unsigned long long)x); surv++; }
            }
        }
        if (c > UINT64_MAX - 64ULL * NB) break;
    }
    fprintf(stderr, "rsieve k=%d x=[%llu,%llu] primes %u..%u survivors=%llu\n", k,
            (unsigned long long)x0, (unsigned long long)x1, pr[0], pr[NP - 1], (unsigned long long)surv);
    return 0;
}
