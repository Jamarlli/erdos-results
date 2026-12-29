"""guide_ctl.py -- guided positive/negative controls for rsearch: a point X follows the unique branch
of the partition containing it; it must reach a leaf iff d(X) <= k (d computed by rdmax)."""
import subprocess, random, sys, os
H = os.path.dirname(os.path.abspath(__file__))
def d_of(X):
    out = subprocess.run([H + "/rdmax"], input=" ".join(map(str, X)) + "\n", capture_output=True, text=True).stdout
    return int(out.split("d=")[1].split()[0])
def guided(X, k, mode):
    env = dict(os.environ, GUIDE=",".join(map(str, X)), QUIET="1")
    out = subprocess.run([H + "/rsearch", str(len(X)), str(k), mode], env=env, capture_output=True, text=True).stdout
    return "GUIDE reaches a leaf" in out
rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
tests = []
tests.append(([1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 27, 29], 5, "o"))
tests.append(([3 * x for x in [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 27, 29]], 5, "o"))
tests.append(([1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29], 5, "o"))
tests.append(([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15], 4, "a"))
tests.append(([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], 4, "a"))
# random small cases, both modes
for _ in range(40):
    m = rng.choice([6, 7]); k = 3 if m == 6 else 4; mode = rng.choice("ao") if m == 7 else "a"
    pool = list(range(1, 30, 2)) if mode == "o" else list(range(1, 16))
    X = sorted(rng.sample(pool, m)); tests.append((X, k, mode))
# random subsets of extremal sets (positive) and perturbed ones (mostly negative)
O13 = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 25, 27]
for _ in range(10):
    X = sorted(rng.sample(O13 + [23, 29, 31, 33], 13)); tests.append((X, 5, "o"))
okc = 0; pos = neg = 0
for X, k, mode in tests:
    d = d_of(X); expect = d <= k; got = guided(X, k, mode)
    pos += expect; neg += (not expect)
    if expect == got:
        okc += 1
    else:
        print("MISMATCH", X, k, mode, "d =", d, "guided leaf =", got)
print("controls: %d/%d agree (%d positive, %d negative)" % (okc, len(tests), pos, neg))
