"""compare13.py -- compare the leaves of my (13,5,odd) run with the project's list.
Each of my leaves is a ray (1 ray) or a 2-dim cone (2 rays); there must be no larger leaf.
usage: compare13.py data_dir xs_13_5_o.txt"""
import re, sys, math
sys.argv, extra = sys.argv[:2] + ["/dev/null"], sys.argv[2]
exec(open(__file__.replace("compare13.py", "classify13.py")).read().split("O14 = list")[0])

leaves = []
cur = None
for line in open(extra):
    if line.startswith("LEAF"):
        r = int(re.search(r"rays (\d+)", line).group(1))
        cur = {"nrays": r, "rays": []}
        leaves.append(cur)
    elif line.startswith("  ray") and cur is not None:
        cur["rays"].append(prim(tuple(int(x) for x in line.split()[1:])))
print("my leaves:", len(leaves), "by number of rays:",
      {k: sum(1 for L in leaves if L["nrays"] == k) for k in sorted({L["nrays"] for L in leaves})})
famset = {frozenset((prim(R1), prim(R2))) for R1, R2 in fams}
myrays, myfams, bad = set(), set(), 0
for L in leaves:
    if L["nrays"] == 1:
        r = L["rays"][0]
        myrays.add(r)
        if r not in rays and not any(in_family(r, R1, R2) for R1, R2 in fams):
            bad += 1
            print("my ray not in the list:", r)
    elif L["nrays"] == 2:
        f = frozenset(L["rays"])
        myfams.add(f)
        if f not in famset:
            bad += 1
            print("my 2-dim leaf not a listed family:", sorted(f))
    else:
        bad += 1
        print("leaf of dimension > 2:", L)
iso = {r for r in rays if not any(in_family(r, R1, R2) for R1, R2 in fams)}
miss_r = [r for r in iso if r not in myrays]
miss_f = [f for f in famset if f not in myfams]
print("listed isolated rays", len(iso), "missing from my leaves", len(miss_r))
print("listed families", len(famset), "missing from my leaves", len(miss_f))
my_iso = {r for r in myrays if not any(in_family(r, R1, R2) for R1, R2 in fams)}
print("my rays", len(myrays), "of which isolated", len(my_iso), "| my 2-dim leaves", len(myfams), "| problems", bad)
