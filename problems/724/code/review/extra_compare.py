"""Reviewer: (i) orders where the P/C1/C2 closure of 2026 inputs beats both the published baseline and
the 2019 closure, vs the certificate; (ii) claimed orders where the closure exceeds the claimed value."""
from pathlib import Path
import importlib.util, sys, io, contextlib
ROOT = Path(__file__).resolve().parents[2]; D = ROOT / "data/review"
def load(p):
    return {a: b for a, b in (map(int, l.split()) for l in p.read_text().split("\n") if l.strip())}
C19, C24, C26 = (load(D / f"closure_{e}.txt") for e in ("2019", "2024", "2026"))
spec = importlib.util.spec_from_file_location("rc", Path(__file__).parent / "review_check.py")
rc = importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
    spec.loader.exec_module(rc)
cert = {int(l.split()[0]): int(l.split()[2]) for l in (ROOT / "data/certificate.txt").read_text().split("\n") if l.strip()}
mine = {n: C26[n] for n in range(500, 10000) if C26[n] > max(rc.baseline(n), C19[n])}
print("P/C1/C2 closure(2026) beats baseline and closure(2019) at", len(mine), "orders >=500")
print("in mine, not in certificate:", {n: (rc.baseline(n), C19[n], mine[n]) for n in mine if n not in cert})
print("in certificate, not in mine:", [n for n in cert if n not in mine])
print("claimed value below closure:", {n: (cert[n], C26[n]) for n in cert if C26[n] > cert[n]})
