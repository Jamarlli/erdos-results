"""check_p24.py -- brute force: P24 = [1,21] + {24,25,27} has no dissociated 6-subset (all 134,596 six-subsets checked) and {1,2,4,8,16} is dissociated, so d(P24) = 5 and M(5) >= 24."""
import itertools
P = list(range(1, 22)) + [24, 25, 27]
def dis(S):
    sums = set()
    for m in range(1 << len(S)):
        s = sum(S[i] for i in range(len(S)) if m >> i & 1)
        if s in sums:
            return False
        sums.add(s)
    return True
n6 = sum(1 for S in itertools.combinations(P, 6) if dis(S))
print(len(P), "elements; dissociated 6-subsets:", n6, "; {1,2,4,8,16} dissociated:", dis((1, 2, 4, 8, 16)))
