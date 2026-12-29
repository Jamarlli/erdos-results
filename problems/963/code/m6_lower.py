"""m6_lower.py -- d([1,43]) = 6, d([1,44]) = 7, and a greedy extension of [1,43] above 43 keeping d <= 6 (gives [1,43] + {47}, so M(6) >= 44)."""
import sys, time
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dfast import has_dissociated
t0 = time.time()
X = list(range(1, 44))
print("d([1,43]) >= 7 ?", has_dissociated(X, 7), "| d([1,44]) >= 7 ?", has_dissociated(X + [44], 7), "%.0fs" % (time.time() - t0), flush=True)
# greedy extension above 43
for x in range(44, 120):
    if not has_dissociated(X + [x], 7):
        X.append(x)
        print("added", x, "size", len(X), flush=True)
print("final", len(X), X, "%.0fs" % (time.time() - t0))
