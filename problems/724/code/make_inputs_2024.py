"""Inputs as of end of 2024 (no Rosin 2026, no Balsa): Miller et al. Table 1 (n<500), Handbook + Miller Thm 4 (n>=500)."""
import sys
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "code"))
from make_inputs import H, T, MILLER_THM4, DUKES_LING, is_prime_power  # noqa: E402
with open(ROOT / "data/inputs_2024.txt", "w") as f:
    for n in range(10000):
        if n < 2:
            b = -1
        else:
            b = T[n] if n < 500 else max(H[n], MILLER_THM4.get(n, 0), DUKES_LING.get(n, 0))
            if n == 500:
                b = max(b, 7)
            if is_prime_power(n):
                b = max(b, n - 1)
        f.write(f"{n} {b}\n")
