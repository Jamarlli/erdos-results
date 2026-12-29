"""Reviewer: which claimed orders could ALSO be reached by a V(m,t) vector (direct construction,
q = mt+1 prime power, gives an ITD(m+2,(m+1)t+1;t), hence N((m+1)t+1) >= m when N(t) >= m)?
A V(m,t) found after 2007 would be a published bound we might have missed. Lists candidates with
m >= claimed new value and N(t) >= m in the 2024-era table."""
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
N = {}
for line in (ROOT / "data/review/in_2024.txt").read_text().split("\n"):
    if line.strip():
        a, b = map(int, line.split()); N[a] = b
N[1] = 10**9
def is_pp(n):
    if n < 2: return False
    p = next(d for d in range(2, n + 1) if n % d == 0)
    while n % p == 0: n //= p
    return n == 1
hits = 0
for line in (ROOT / "data/certificate.txt").read_text().split("\n"):
    if not line.strip(): continue
    n, pub, new = map(int, line.split()[:3])
    for m in range(new, 60):
        if (n - 1) % (m + 1): continue
        t = (n - 1) // (m + 1)
        if t >= 1 and is_pp(m * t + 1) and N.get(t, 0) >= m:
            hits += 1
            print(f"n={n} claimed {new}: V({m},{t}) in GF({m*t+1}) would give N(n)>={m} (N({t})>={N.get(t)})")
print("V(m,t) candidate threats:", hits)
