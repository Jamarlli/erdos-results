"""guide2.py -- guided positive/negative controls for xsearch: a set X (sorted) must reach a
leaf of (n,k,mode) iff it has no dissociated (k+1)-subset (d computed here by brute force)."""
import random, subprocess, sys, os, itertools
H = os.path.dirname(os.path.abspath(__file__))
random.seed(2026)


def has_diss(X, size):
    X = sorted(X)
    n = len(X)

    def rec(start, sums, cnt):
        if cnt == size:
            return True
        for i in range(start, n - (size - cnt) + 1):
            sh = sums << X[i]
            if sums & sh == 0 and rec(i + 1, sums | sh, cnt + 1):
                return True
        return False
    return rec(0, 1, 0)


def run(X, k, mode):
    env = dict(os.environ, GUIDE=",".join(map(str, X)))
    out = subprocess.run(["nice", "-n", "19", "timeout", "300", H + "/xsearch", str(len(X)), str(k), mode],
                         env=env, capture_output=True, text=True).stdout
    return "LEAF" in out


cases = []
win = [tuple(map(int, l.split())) for l in open(H + "/../../data/referee2/win13_51.txt")]
for X in random.sample(win, 8):
    cases.append((list(X), 5, "o"))            # positive (d <= 5)
for X in random.sample(win, 4):                 # dilate by an odd factor: still positive
    cases.append([3 * x for x in X], ) if False else cases.append(([5 * x for x in X], 5, "o"))
cnt = 0
while cnt < 8:                                  # random odd 13-sets: mostly negative
    X = sorted(random.sample(range(1, 80, 2), 13))
    cases.append((X, 5, "o")); cnt += 1
for _ in range(6):                              # perturb a positive set by one element
    X = list(random.choice(win)); i = random.randrange(13)
    y = random.choice([v for v in range(1, 80, 2) if v not in X]); X[i] = y
    cases.append((sorted(X), 5, "o"))
A = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15]
cases.append((A, 4, "a")); cases.append(([7 * a for a in A], 4, "a"))
for _ in range(4):
    X = sorted(random.sample(range(1, 40), 13)); cases.append((X, 4, "a"))
agree = pos = neg = 0
for X, k, mode in cases:
    expect = not has_diss(X, k + 1)
    got = run(X, k, mode)
    agree += (expect == got); pos += expect; neg += (not expect)
    if expect != got:
        print("DISAGREE", X, k, mode, "expected leaf" if expect else "expected no leaf")
print("guided controls:", agree, "/", len(cases), "agree (", pos, "positive,", neg, "negative )")
