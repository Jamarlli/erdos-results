# Reviewer: Remark D. For n = n0 mod M, check some p^2 | n + 2^(2^k), p in P, for k in [0, 400).
n0, M = 103937290805729, 125099974736100
P = [3, 5, 7, 13, 17, 241]
Q = 4
for p in P: Q *= p * p
print("M == 4*prod p^2:", M == Q, " n0 odd:", n0 % 2 == 1)
bad = []
for k in range(400):
    if not any((n0 + pow(2, 2 ** k, p * p)) % (p * p) == 0 for p in P):
        bad.append(k)
print("k in [0,400) with no p^2 witness:", bad)
# periodicity: x_k mod p^2 for k >= 3 has period | 24 (so [40,400) covers all k >= 40)
print("period ok:", all(pow(2, 2 ** k, p * p) == pow(2, 2 ** (k + 24), p * p) for p in P for k in range(3, 40)))
