"""count148.py -- how many of the listed rays lie inside a listed family (open 2-dim cone)?"""
import sys
sys.argv = [sys.argv[0], sys.argv[1], "/dev/null"]
exec(open(__file__.replace("count148.py", "classify13.py")).read().split("O14 = list")[0])
inside = [r for r in rays if any(in_family(r, R1, R2) for (R1, R2) in fams)]
print("rays", len(rays), "inside a family", len(inside), "isolated", len(rays) - len(inside))
