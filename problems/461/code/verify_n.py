"""Second independent check of a certificate given by n itself (no offsets, no CRT, no trial division).

s_t(m) = gcd(m, P) where P = prod_{p<t} p^{k_p} with p^{k_p} > n+t, so every p-power dividing m
is captured.  Counts the distinct values over m in [n+1, n+t].

usage: python verify_n.py n_file t [f_claimed]
"""
import sys
import gmpy2


def main():
    n = gmpy2.mpz(open(sys.argv[1]).read().strip())
    t = int(sys.argv[2])
    P = gmpy2.mpz(1)
    p = gmpy2.mpz(2)
    while p < t:
        pk = p
        while pk <= n + t:
            pk *= p
        P *= pk
        p = gmpy2.next_prime(p)
    vals = set()
    for m in range(1, t + 1):
        M = n + m
        vals.add(int(gmpy2.gcd(P % M, M)))
    f = len(vals)
    print(f"t={t} digits(n)={len(str(n))} f={f} ratio={f / t:.6f}")
    if len(sys.argv) > 3:
        assert f == int(sys.argv[3]), "MISMATCH"
        print("OK")


if __name__ == "__main__":
    main()
