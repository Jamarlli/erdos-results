"""guide_controls.py -- positive/negative controls for indep.c (adapted from guide_controls.py) (sibling exclusion, inherited
statuses, odd check).  For a given increasing odd set X with |X| = n, GUIDE=X makes the search
follow the unique branch of its partition that contains X.  If d(X) <= k the run must end in a
leaf ("GUIDE LEAF"); if d(X) > k it must fail.  d(X) is computed independently (dfast.py).

usage: guide_controls.py K trials seed
"""
import os, random, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dfast import d_witness

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, "indep")


def run_guided(X, k):
    env = dict(os.environ, GUIDE=",".join(map(str, X)), QUIET="1")
    out = subprocess.run([BIN, str(len(X)), str(k), "o"], env=env, capture_output=True, text=True, timeout=600).stdout
    if "GUIDE reaches a leaf" in out:
        return True
    if "GUIDE dies" in out:
        return False
    raise RuntimeError("no verdict: " + out[-300:])


def random_low_d_set(k, rng):
    """random odd set with d <= k: grow greedily inside [1, 4*2^k] (rejection)"""
    top = 4 << k
    X = []
    cand = list(range(1, top, 2))
    rng.shuffle(cand)
    for c in cand:
        Y = sorted(X + [c])
        if d_witness(Y)[0] <= k:
            X = Y
    return X


def main():
    k, trials, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    rng = random.Random(seed)
    stats = {"pos_ok": 0, "pos_bad": 0, "neg_ok": 0, "neg_bad": 0}
    for t in range(trials):
        X = random_low_d_set(k, rng)
        # positive: X itself and a random subset of size >= k+2
        sub = sorted(rng.sample(X, rng.randint(min(len(X), k + 2), len(X))))
        for Y in (X, sub):
            ok = run_guided(Y, k)
            stats["pos_ok" if ok else "pos_bad"] += 1
            if not ok:
                print("POSITIVE CONTROL FAILED", Y)
        # negative: add one element that raises d above k
        cand = [c for c in range(1, 8 << k, 2) if c not in X]
        rng.shuffle(cand)
        for c in cand:
            Z = sorted(X + [c])
            if d_witness(Z)[0] > k:
                ok = run_guided(Z, k)
                stats["neg_bad" if ok else "neg_ok"] += 1
                if ok:
                    print("NEGATIVE CONTROL FAILED", Z)
                break
        print(t, len(X), X, stats, flush=True)
    print("FINAL", stats)


if __name__ == "__main__":
    main()
