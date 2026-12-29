"""Inputs as of 2019 (Handbook 2007 + Dinitz updates + Todorov 2012 N(14)>=4, Abel 2015 N(18)>=5, N(60)>=5,
Janiszczak-Staszewski 2019 N(35)>=6, N(48)>=10, N(63)>=8, N(96)>=8). JS 2019 state (unlisted) that Wilson's
theorems give >700 improvements for 100<=n<=10000 from their values; anything derivable from these inputs
is treated as already known."""
import sys
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "code"))
from make_inputs import H, DUKES_LING, is_prime_power  # noqa: E402
UPD = {14: 4, 18: 5, 60: 5, 35: 6, 48: 10, 63: 8, 96: 8, **DUKES_LING}
with open(ROOT / "data/inputs_2019.txt", "w") as f:
    for n in range(10000):
        b = -1 if n < 2 else max(H[n], UPD.get(n, 0), n - 1 if is_prime_power(n) else 0)
        f.write(f"{n} {b}\n")
