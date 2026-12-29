"""Build the input tables for propagate.c.

data/inputs_2007.txt : Handbook 2007 Table 3.87 only (sanity run).
data/inputs_pub.txt  : best published lower bound we know of for each n < 10000:
    n < 500 : Miller-Abel-Valkov-Fraser 2024 Table 1, then Rosin 2026 Table 1, Balsa N(478) >= 7;
    n >= 500: Handbook 2007 Table 3.87 (+ Dinitz web updates), Dukes-Ling 2014 Table 1, Miller et al. 2024 Thm 4;
    all n   : prime powers q -> q-1; Rosin 2026 Thms: N(n) >= 4 (n > 10), N(n) >= 6 (n > 68).
"""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "code"))
from search import load_table, ROSIN, BALSA, is_prime_power  # noqa: E402

MILLER_THM4 = {567: 8, 936: 8}
# Dukes-Ling, arXiv:1401.1466 (2014), Table 1 (three-factor product, Thm 2.2)
DUKES_LING = {936: 8, 1224: 8, 1144: 8, 5168: 16, 6800: 16, 9424: 16, 7429: 17, 9367: 17}
for n in (622, 635, 754, 756, 764, 766, 774, 778, 802, 810, 822, 826, 894, 906, 916, 920):
    MILLER_THM4[n] = 10

H = {}
for line in (ROOT / "data/handbook2007_table387.txt").read_text().splitlines():
    if line.startswith("#"):
        continue
    a, b = line.split()
    H[int(a)] = int(b)
T = load_table()


def pub(n):
    if n < 2:
        return -1
    b = T[n] if n < 500 else max(H[n], MILLER_THM4.get(n, 0))
    if n == 500:
        b = max(b, 7)
    if is_prime_power(n):
        b = max(b, n - 1)
    b = max(b, ROSIN.get(n, 0), BALSA.get(n, 0), DUKES_LING.get(n, 0))
    if n > 10:
        b = max(b, 4)
    if n > 68:
        b = max(b, 6)
    return b


with open(ROOT / "data/inputs_2007.txt", "w") as f:
    for n in range(10000):
        f.write(f"{n} {-1 if n < 2 else H[n]}\n")
with open(ROOT / "data/inputs_pub.txt", "w") as f:
    for n in range(10000):
        f.write(f"{n} {pub(n)}\n")
print("ok")
