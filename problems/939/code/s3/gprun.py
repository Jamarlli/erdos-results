"""Run a GP script through cypari2 (no gp binary on this machine).
Chunks are separated by blank lines; inside a chunk newlines are dropped, so statements must end
with ';' (lines starting with '\\\\' are comments).  usage: gprun.py file.gp [-m MB] [-e 'gp code']..."""
import sys
import cypari2

pari = cypari2.Pari()
args = sys.argv[2:]
mb = 200
extra = []
while args:
    a = args.pop(0)
    if a == '-m':
        mb = int(args.pop(0))
    elif a == '-e':
        extra.append(args.pop(0))
pari.allocatemem(mb * 10**6, silent=True) if hasattr(pari, 'allocatemem') else None
src = open(sys.argv[1]).read()
chunks, cur = [], []
for line in src.split('\n'):
    s = line.strip()
    if s.startswith('\\\\'):
        continue
    if s == '':
        if cur:
            chunks.append(' '.join(cur))
            cur = []
    else:
        cur.append(s)
if cur:
    chunks.append(' '.join(cur))
chunks += extra
for c in chunks:
    r = pari(c)
    sys.stdout.flush()
