# Erdős #461 — notes

## Statement (Formal Conjectures `erdos_461`)
`s_t(m)` = product of the prime factors `p < t` of `m`, with multiplicity (FC: `(m.primeFactorsList.filter (· < t)).prod`).
`f(n,t)` = number of distinct values of `s_t(m)` for `m ∈ [n+1, n+t]`.
FC asks: `∃ c > 0, ∀ n t : ℕ, c·t ≤ f(n,t)`. (Note: n = 0 is allowed, then m runs over [1,t]; t = 0 trivial.)

## State of the art (sources actually opened, 2026-12-28)
- FC file `ErdosProblems/461.lean`: status research open; Erdős–Graham [ErGr80, pp. 91–92] claim `f(n,t) ≫ t/log t`.
- Plasma wiki E0461: no claims; records the exact period reduction (f depends on n mod `M_t = ∏_{p<t} p^{e_p}`, `p^{e_p}` least power `≥ t`; counts equal the number of distinct `gcd(m, M_t)`).
- erdosproblemaday.com/problem/461 and every attempt linked from it (re-read 2026-12-28, read-only):
  * EPAD working report (26 Jul 2026, /report/461): period reduction; exact minima `m(t) = min_n f(n,t)` for t ≤ 13 (`= ⌊t/2⌋+1` for 3 ≤ t ≤ 13); CRT certificate `f(n,500)=218` (0.436). It already cites the averaging value `1 − e^{−γ} ≈ 0.4385` as "the comment's asymptotic".
  * DotCSV (18 Dec, verdict UNVERIFIED, /submission/de8cad): `f ≫ t` when the primes in `[t^{1−β}, t)` dividing `n + x_p` have reciprocal mass ≥ ρ and `x_p` is a fixed shift or a quadratic rule. Uses the capacity step "labels ≥ c₀t/4 occur at most 1 + 4/c₀ times" and cites Davis's notes (one applies Green–Ruzsa arithmetic Kakeya).
  * Javi Lopez (22 Dec, VERIFIED, /submission/73w2h8): `f ≥ c(K,δ,α)·t` when large primes divide `bn − a` with reciprocal mass ≥ α, `|a| ≤ t^K`, `b ≤ √t`; proved in Lean. Reduces to "≫ t integers with squarefree part ≫ t".
  * backlands420 (24 Dec, VERIFIED, /submission/5vsybf): m(14..17) = 8, 8, 9, 9.
  * thealex9817 (25 Dec, VERIFIED, /submission/x28hda): attained values (not proven minima) for t = 18..22.
  * David Balsa (25 Dec, VERIFIED, /submission/rxet6g): f(n,500)=212, f(n,1000)=420, f(n,2000)=816 (0.408).
  * Nicolas Fernando Martini (25 Dec, VERIFIED, /submission/evg5zv): f = 203, 396, 771, 1564, 3102, 6113 at t = 500, 1000, 2000, 4000, 8000, 16000; best ratio 6113/16000 = 0.3820625.
  * Juan Beltran (27 Dec, PARTIAL, /submission/63ajqh): m(65..67) = 32, m(68..69) = 33 (EPAD reran the t=65 search, not the t=68 one); m(70) ∈ {33,34}. Credits quantavane (GitHub, 20 Nov: exact m(t) for t ≤ 54 and even t ≤ 64, and f(n,2560) = 1004, ratio 0.392) and Foundation-0 (GitHub, 19 Dec: t ≤ 56), and lists AlecKriebel/Math PR 1181 (f(N,500) = 208).
  * nobody has a uniform lower bound better than `t/log t`, nor an upper-bound family with ratio → 0.
- Added at the final referee pass (2026-12-28):
  * C. Davis's notes (GitHub `1337isnot1337/solved-conjectures`, commit ff181f5, research/bounty-session-2026-11-21/erdos461; cited by DotCSV): README (the gcd reduction and the collision rule `2s | m − m'`, i.e. L0 and L1), kakeya-completion.md (Green–Ruzsa: all multiples of the primes in `(t/K, t)` fit in O(t/K) fixed positions, `K = exp(Θ(log t/log log t))`), prime-fibres.md (an incidence inequality of order `t log log t/log t`), prime-factor-limits.md, conditional-concentration.md, entropy-obstruction.md, buchstab-averages.md.
  * buchstab-averages.md reports Pr_Huang's forum post (10 Sep 2026): averaging over n near `t²` gives `limsup_t min_n f(n,t)/t ≤ 1 − log 2 ≈ 0.3069`. So every admissible c is at most `1 − log 2`, and the certificate below is only the smallest *explicit* ratio, not a better bound on c. At t = 2000 this averaging is far from its limit: code/smallheight.py scans the blocks n = 0, 2000, …, 1.6·10^7 and finds at best f = 1038 (data/smallheight_2000.txt).
  * Ege Öztaş, GitHub `egeoztass/erdos-461-lean` (7 Dec 2026, Lean, README only): uniformly `f(n,t) ≥ ⌊√t⌋` and `f(n,t) ≥ t^{1−ε}` for `t ≥ T(ε)`.
  * Yi Yu, Zenodo 24705985, 24721862, 24721864 (1 Dec 2026, abstracts only): `f(n,t)/t → 1 − e^{−γ}` outside a set of n of tiny density (typical n, not uniform).
- GitHub `mysticflounder/erdos-461-gap` (created 27 Dec 2026, not on EPAD; read its README only): a 61-page manuscript claiming that along any sequence with `f/t → 0` and `log s/log t → 1` in probability, a uniform position's value repeats more than `exp(K(log log t)²)` times; Lean covers only parts, with explicit hypotheses. Not refereed. Nothing below depends on it.
- OEIS A401328 (the array f(n,k)), no theory.
- Plasma library card for Erdős–Graham 1980 (`plasma-ai/erdos`, read with `gh api`, read-only): the card notes that the book "will almost never give proofs". The E0461 page says the `t/log t` lower bound was only "inspected at statement depth", so no proof of it is on record there either. The Plasma wiki has no research notes for E0461.

## My reading of the problem
Upper side: the trivially symmetric choice `n + c ≡ 0 (mod M_t)` gives `s(n+c+j) = |j|`, so `f ≈ t/2`; averaging over n gives
`min_n f ≤ (1 - e^{-γ} + o(1)) t ≈ 0.4385 t` (Mertens). Optimised certificates reach 0.382 (Martini).
Lower side: the only general tools (sieve capacity `|C_d| ≤ ρ*(t/d)`, log-mass `Σ log s(m) ≥ log (t-1)!`)
are known to be far from linear. The question is whether the minimum ratio decays to 0 (NO) or stabilises (YES).

(Attempts, results and dead ends follow below, each claim labelled (a)–(d).)

**Outcome (2026-12-28): PARTIAL.**
- New certificate `f(n,2000) = 763` (ratio 0.3815), checked by three independent routes. It lowers the best explicit ratio, 0.3820625, by 0.15 % (relative); it says nothing about the open question.
- Exact reduction L2: YES ⟺ for some fixed K, linearly many m have `s_t(m) ≥ t/K` (elementary; the capacity half is already in DotCSV's submission).
- Rigorous bounds for the necessary weakening at threshold `√t` (L6, L6').
- Diagnosis in §6: the missing piece is a Kakeya-type bound for progressions with prime differences. The problem stays open.

Labels: (a) elementary-rigorous, (b) rigorous modulo the named theorem, (c) plausible / sketch, not verified, (d) computational only.

## Conventions
`W = (n, n+t]`. Position `i ∈ [0,t)` stands for `m = n+1+i`. Offset `o_p = −(n+1) mod p^{e_p}`, so `p^k | m ⟺ i ≡ o_p (mod p^k)` for `k ≤ e_p`.
`C_v = {m ∈ W : s(m) = v}`. `f` is the number of non-empty classes. `m(t) = min_n f(n,t)`.

## 1. Elementary facts

**L0 (a)** [already on Plasma] `f(n,t)` depends only on `n mod M_t`, and equals `#{gcd(m, M_t) : m ∈ W}`.
Proof: two distinct `m, m' ∈ W` cannot both be divisible by `p^{e_p} ≥ t`. So `gcd(m,M_t) = gcd(m',M_t)` forces `v_p(m) = v_p(m') < e_p` for every `p < t`, hence `s(m) = s(m')`. The converse is clear.

**L1 (a)** If `t ≥ 3`, `m ≠ m'` in `W` and `s(m) = s(m') = v`, then `2v | m − m'`.
Proof: `m/v` and `m'/v` have no prime factor `< t`, so both are odd.
Hence `|C_v| ≤ 1 + ⌊(t−1)/(2v)⌋`. Values `≥ t/2` occur once; values `≥ t` occur once because `v | m − m'`.

**L2 (a)** (reduction to a threshold count). For `K ≥ 2` let `B_K(n,t) = #{m ∈ W : s(m) ≥ t/K}`. Then
`B_K(n,t)/(1 + K/2) ≤ f(n,t) ≤ B_K(n,t) + t/K`.
Proof: by L1 a class with value `≥ t/K` has at most `1 + K/2` elements; there are fewer than `t/K` values `< t/K`.
Hence (take `K = 2/c` in either direction):
- **YES ⟺ there exist K and c > 0 with `B_K(n,t) ≥ c·t` for all n, t**;
- **NO ⟺ for every K, `inf_{n,t} B_K(n,t)/t = 0`**.

So the question is exactly this: can n be chosen so that all but o(t) of the t-smooth parts in the window are o(t)?

**L3 (a)** (mass identity). `∏_{m∈W} gcd(m,M_t)` is divisible by `∏_{p<t} p^{v_p(t!)}`, because `#{m ∈ W : p^k | m} ≥ ⌊t/p^k⌋`. So `Σ_m log s(m) ≥ log t! − log t`.
Consequence (a): if `B_K(n,t) = εt`, the bad positions carry `Σ_bad log s(m) ≥ t(log K − 1) + εt·log(t/K) − O(log t)`.
So a NO-configuration must pile an excess log-mass of order `t log K` onto o(t) positions ("stacking").

**L4 (b, Mertens' third theorem; known: the EPAD July report already cites `1 − e^{−γ}` as "the comment's asymptotic").**
For n uniform mod `M_t`, the offsets are independent and uniform (CRT), and `P(s(m) = d) = (1/d)·∏_{p<t}(1 − 1/p)` for `d < t`. So:
- `E #{m : s(m) ≥ t} = t·(1 − H_{t−1}·∏_{p<t}(1 − 1/p)) = (1 − e^{−γ} + O(1/log t))·t`;
- `E #{distinct values < t} ≤ Σ_{v<t} min(1, tP/v) = O(t·log log t/log t)`, where `P = ∏_{p<t}(1 − 1/p)`.

Hence `m(t) ≤ (1 − e^{−γ} + o(1))·t ≈ 0.4385·t`.

## 2. Lower-bound side: what standard tools give and where they stop

**L5 (b, arithmetic large sieve, Montgomery–Vaughan form `S ≤ (N + Q²)/L`).** For fixed `θ < 1`, uniformly in n,
`#{m ∈ W : s(m) < t^θ} ≤ (2·log(1/(1−θ)) + o(1))·t`.
Proof: `m = d·r` with `d < t^θ` and r free of primes `< t`, lying in an interval of length `t/d`. That gives `≤ (2 + o(1))·(t/d)/log(t/d)` choices of r; sum over d.

Consequences:
- `min_n #{m : s(m) ≥ t^θ} ≥ (1 − 2·log(1/(1−θ)) − o(1))·t`. The method gives a linear count only for `θ < 1 − e^{−1/2} ≈ 0.393`; nothing is proved for larger θ;
- the capacity bound `f ≥ t^{1 − e^{−1/2} − o(1)}`, weaker than the Erdős–Graham `t/log t`.

At `θ = 1/2` the sieve bound is `2 log 2 · t ≈ 1.39t > t`, which gives nothing. The upper-bound linear sieve is sharp for this kind of sum (Selberg's parity examples), so going past `θ ≈ 0.39` needs information the sieve does not see (c).
The Erdős–Graham bound `f ≫ t/log t` is stronger than the capacity bound; I did not reconstruct their argument.

**L6 (b, Mertens' second theorem)** — the "Problem K" bound.
Setup: let `S_p` be the multiples of p in W and `U = ∪_{√t<p<t} S_p` (any n). Every `m ∈ U` has `s(m) > √t`. Two lines `S_p, S_{p'}` meet in at most one point (`pp' > t`), and `|S_p| ≥ ⌊t/p⌋`. With `Q = √(t log t/2)`, Bonferroni gives
`|U| ≥ Σ_{√t<p≤Q} (t/p − 1) − C(π(Q), 2) = (t/log t)·(log log t − O(1))`.
Hence `min_n #{m ∈ W : s(m) ≥ √t} ≥ (1 − o(1))·t·log log t/log t`.
The bound is rigorous for each listed t (a; exact integer computation, code/bonferroni.py, output in data/bonferroni.txt), using primes only and the best initial segment:

| t | 400 | 1600 | 6400 | 10^5 | 10^6 | 10^7 |
|---|---|---|---|---|---|---|
| `min #U` ≥ | 57 (0.1425t) | 256 (0.1600t) | 873 (0.1364t) | 12254 (0.1225t) | 112979 (0.1130t) | 1043939 (0.1044t) |

(The Dawson–Sankoff refinement of Bonferroni gives nothing better here.)

**L6' (a), the same with all moduli.** For every integer `d ∈ [T, t)` we have `d | s_t(m)` on `S_d`, `|S_d| ≥ ⌊t/d⌋` and `|S_d ∩ S_{d'}| ≤ ⌈t/lcm(d,d')⌉`. So any family D gives
`#{m : s_t(m) ≥ T} ≥ Σ_D ⌊t/d⌋ − Σ_{pairs} ⌈t/lcm(d,d')⌉`, for every n.
With `T = ⌈√t⌉` and D chosen greedily (code/greedy_bonf.py, output in data/greedy_bonf.txt):

| t | 400 | 1600 | 6400 | 10^5 | 10^6 |
|---|---|---|---|---|---|
| `min_n #{m ∈ W : s_t(m) ≥ ⌈√t⌉}` ≥ | 99 (0.2475t) | 367 (0.2294t) | 1348 (0.2106t) | 20135 (0.2014t) | 186717 (0.1867t) |

Asymptotically this method gives `≫ t/√(log t)` — (c), sketch:
- take `d ∈ [√t, A√t]` free of primes `< exp(μ√log t)`;
- pair penalties are `≤ gcd(d,d')`, and `Σ gcd = Σ_e φ(e)·C(N_e,2)`;
- the fundamental lemma of the sieve handles `N_e`;
- optimising gives about `0.24·t/√log t`.

That beats `t log log t/log t` but is still o(t). For comparison, the annealed minimum of the same count is in §5.

This is all I can prove at `θ = 1/2`. A linear bound there is necessary for YES (L2 with `K ≤ √t`), and it is open.

**L7 (a)** (stacked positions give distinct values). Let `X_s` be the positions divisible by two primes in `(√t, t)`. Then
`f ≥ |X_s| + #{p ∈ (√t,t) : S_p ⊄ X_s}`.
Stacked values are `> t`, hence unique. An unstacked point of `S_p` has a value with exactly one prime factor in `(√t, t)`, namely p, so the value determines p.
On its own this only reaches about `t/log t`.

**Dead ends, each tried:**
1. *log-mass + lcm (b, Chebyshev).* Work with `g(m) = gcd(m, M_t)` instead of `s(m)`. (The first version used s; the reviewer showed that is false, since one position can have `v_2(m) = 10^6`, so lcm of the s-values is not bounded by `M_t`.) L3 holds for g, because terms with `p^k > t` drop out, and `#{g ≥ t/K} ≤ #{s ≥ t/K}`. Bad positions are almost coprime, since `gcd(g(m), g(m')) | m − m'`, and the g-values divide `M_t`. So `Σ_bad log g ≤ log M_t + C(B,2)·log t`, with `log M_t ≈ 2t`. Combined with L3 this gives only `B_K ≳ √(2t(log K − 3)/log t)`.
2. *Recursion through sub-windows (c).* The multiples of p in W are a window of length about `t/p` for the reduced numbers `m/p`. This gives inequalities like `β(t) ≥ min_p β(t/p) − √(2/λ)`, with `λ = Σ 1/p` over the primes used. The losses add up like `√(log log t)` over the scales, so the recursion does not close.
3. *Counting relaxation (c).* The global constraints a sieve sees are the counts `N(d) = #{m : d | s(m)} ∈ {⌊t/d⌋, ⌈t/d⌉}` plus the class caps. These can be met with o(t) bad positions carrying huge s, since one bad position serves every large d at once. My LP sketch allows a bad density of about `1/log log t`. So no argument that uses only counts can prove YES: a proof must use how the residue lines are arranged (incidences).
4. *Problem K by large sieve or incidences.* All moduli are `> √t`, so the arithmetic large sieve with `Q ≤ √t` sees nothing. Pair counting (L6) and Cauchy–Schwarz (`|U| ≥ I²/(I + L²)`) both stop at `t·log log t/log t`.
5. *Heuristics (c).* An entropy/rigidity count favours YES: the families of sub-windows reachable by `p^{−1}`-dilations are too small to be good for `p ∈ (√t, t/log t)`. An independence heuristic favours NO: each scale lowers the bad fraction by a constant factor at cost o(t). Neither is a proof.

## 3. Upper-bound side: computations (d); certificates re-checked exactly

**Code.**
- `code/anneal.c`: simulated annealing over the offsets, with additive 64-bit hashing of valuation profiles. Moves: a random residue, or "align p on position i".
- `code/check.py`: an independent checker. It rebuilds n by CRT from the offsets, then factors `n+1..n+t` by literal trial division of the big integers. For `t ≤ 400` it also uses `sympy.factorint`. `--perturb` changes one residue (negative control); `--dump-n` writes n.
- `code/verify_n.py`: a third route from n alone, `s_t(m) = gcd(m, ∏ p^{k_p})` with gmpy2. It uses no offsets, no CRT and no trial division.
- Other scripts: `anneal_e.c` (minimises `#{s ≥ t/K}`), `kakeya.c` (Problem K; writes its best residues), `kcheck.py` (independent recount of a saved Problem K configuration), `count_thr.py` (independent recount of `#{s ≥ T}` for an anneal_e configuration), `bonferroni.py` and `greedy_bonf.py` (rigorous bounds L6, L6'), `baseline.py` (random n).
- All annealers take either an iteration count or `sSECS` (a wall-clock budget, so runs under `timeout` always finish and print).

**Controls.** `direct(n,t)` reproduces the known witnesses:

| n | t | f |
|---|---|---|
| 55433 | 13 | 7 |
| 55433 | 12 | 7 |
| 360352 | 14 | 8 |
| 360352 | 15 | 8 |
| 360351 | 16 | 9 |
| 2162151 | 17 | 9 |
| 12252230 | 18 | 10 |

It also gives `f(0,10)=10`, `f(0,13)=12` and `f(0,20)=20`. The perturbation changes f, and a wrong claimed f raises `MISMATCH`.

**Results:**

| t | best f found | f/t | random n: mean f/t | file | checked |
|---|---|---|---|---|---|
| 13 | 7 | 0.538 (= known m(13)) | | data/test_13.txt | check.py |
| 17 | 9 | 0.529 (= known m(17)) | | data/test_17.txt | check.py |
| 30 | 16 | 0.533 | | data/test_30.txt | check.py |
| 200 | 87 | 0.435 | 0.699 | data/a200_s7.txt | check.py + sympy route; perturbation gives 88 |
| 400 | 168 | 0.420 | 0.676 | data/a400_s11.txt | check.py + sympy route; perturbation gives 170 |
| 2000 | **763** | **0.3815** | 0.640 | data/a2000_s5.txt; n in data/a2000_s5_n.txt | see below |
| 4000 | 1617 | 0.4042 | 0.627 | data/a4000_s23.txt | check.py (n has 3432 digits) |

The t=4000 run had only about 7 CPU-minutes on the busy machine, so it is undertrained; its ratio is not informative.

The t=2000 certificate was checked three ways (data/check_2000.txt):
- check.py (CRT plus trial division) gives 763;
- verify_n.py (gcd route, from n alone) gives 763;
- negative controls: the perturbation gives 764; claiming 762 raises `MISMATCH` in both checkers; `n+7919` gives 1273, which is the random level.

verify_n.py also reproduces the controls `f(55433,13)=7`, `f(360351,16)=9`, `f(2162151,17)=9` and `f(12252230,18)=10`.

Random baseline (code/baseline.py, data/baseline.txt). The sampled mean of `#(s ≥ t)/t` matches the exact L4 formula (positive control):

| t | 200 | 400 | 2000 | 4000 |
|---|---|---|---|---|
| sampled `#(s ≥ t)/t` | 0.389 | 0.388 | 0.397 | 0.400 |
| exact L4 value | 0.390 | 0.389 | 0.3975 | 0.4004 |

The limit `1 − e^{−γ} ≈ 0.4385` for f/t is approached slowly: the distinct small values only decay like `log log t/log t`.

**New certificate.** `f(n,2000) = 763` (ratio 0.3815).
- It beats the earlier t=2000 certificates (771 Martini, 816 Balsa, on EPAD).
- It is below the smallest explicit ratio in the sources listed at the top (as of 2026-12-28): Martini's 0.3820625, `f = 6113` at `t = 16000`. The gain is 0.15 % (relative). It is a real certificate but says nothing about the open question.
- Consequence (a): any admissible c in `erdos_461` satisfies `c ≤ 763/2000 = 0.3815`. This is weaker than the known asymptotic bound `c ≤ 1 − log 2` (see the top); the certificate is new only as an explicit value.
- Continuing the anneal from this optimum for another 20M moves did not improve it.

## 4. Structure of optimised configurations (d) (code/analyze.py, garbage.py, subwin.py)

**t = 2000, f = 763.**
- 602 positions have `s ≥ t` (30%); there are 161 distinct values `< t`.
- Class sizes `|C_1| = 165, |C_2| = 92, |C_3| = 71, …`: small classes look "prime-like".
- 68% of positions are free of primes `> √t`, and only 7.4% of those are bad. Garbage is mostly where big-prime lines are stacked (350 positions carry two or more primes `> √t`).
- Multiples of mid-size primes, bad rate (`s ≥ t`), compared like for like (data/subwin_2000.txt; random n = 20 random offset vectors, fixed seed):

  | p range | optimiser, unstacked | random n, unstacked | optimiser, all multiples | random n, all multiples (exact) |
  |---|---|---|---|---|
  | (44.7, 95.6] | 34.2% | 43.6% | 73.8% | 70.4% |
  | (95.6, 204.5] | 43.8% | 55.2% | 83.8% | 76.0% |

  Among unstacked multiples the optimiser is about 10 points better than random; over all multiples it is worse, because it piles the bad positions onto stacked ones. (An earlier version compared 34% and 44% with 70% and 76%. That was not like for like: the random column counted all multiples. The reviewer caught it; code/subwin.py is fixed.)

**t = 400, f = 168.** With threshold 30 there are 151 bad positions, 114 of them divisible by a prime `> 30`.

## 5. Threshold counts and Problem K by annealing (d)

**Threshold counts `B_K = min_n #{m : s ≥ t/K}`.** Annealed upper bounds (code/anneal_e.c, data/e*_*.txt), as fractions of t:

| K | t=100 | t=200 | t=400 |
|---|---|---|---|
| 4 | 0.27 | 0.25 | 0.2275 |
| 8 | 0.36 | 0.325 | 0.315 |

- `K ≤ 2` is trivial (a): the configuration `n+c ≡ 0 mod M_t` gives `s(n+c+j) = |j|`, so `B_1 = 1` and `B_2 ≤ 2`.
- `B_4/t · log log t ≈ 0.41` at all three sizes. That fits `c/log log t`, but there are only three small t.
- All eight values above, and the threshold-√t values below, were recounted exactly by count_thr.py (CRT plus trial division; data/count_thr.txt).

**Threshold √t.** Annealed upper bound for `min_n #{m : s_t(m) ≥ √t}`, against the rigorous lower bound L6':

| t | annealed (upper) | rigorous (lower) |
|---|---|---|
| 400 | 164 (0.4100t) | 99 (0.2475t) |
| 1600 | 697 (0.4356t; 8-minute run) | 367 (0.2294t) |

So at t = 400 the true minimum of `#{m : s ≥ 20}` lies in [99, 164]. Positions with `s ≥ √t` come from big primes (Problem K) and also from stacked small primes, which is why these counts are well above Problem K's.

**Problem K (`min |U|/t`).** Annealed upper bound against rigorous lower bound. code/kakeya.c now writes the best residues; code/kcheck.py recounts |U| from them on its own (data/kcheck.txt, with a negative control: shifting one residue gives 94 ≠ 86, `MISMATCH`).

| t | annealed |U| (saved config) | moves | rigorous (L6) | random residues, exact `1 − ∏(1 − 1/p)` |
|---|---|---|---|---|
| 400 | 86 = 0.2150t (data/kak400_s1.txt) | 78M | 0.1425 | 0.4558 |
| 1600 | 400 = 0.2500t (data/kak1600_s7.txt) | 2.2G (600 s) | 0.1600 | 0.4900 |
| 6400 | 1637 = 0.2558t (data/kak6400_s8.txt) | 2.7G (840 s) | 0.1364 | 0.4863 |

Run log: data/kakeya_rerun.log. The first runs reported 85 (t=400), 399 (t=1600) and 1646 (t=6400) but saved no residues (data/kakeya_long.txt keeps their summary lines); 85 and 399 could not be reproduced, so they are not claimed. The annealed ratio rises with t (+0.035, then +0.006); three sizes cannot say whether it levels off.
(a) If `min |U| ≥ c·t` held for all t, then `min_n #{m : s_t(m) ≥ √t} ≥ c·t`, i.e. the threshold-√t statement (necessary for YES) would hold, because `U ⊆ {s > √t}`. Whether that hypothesis holds is open; the data above neither confirm nor refute it. It would not give YES.

## 6. Diagnosis (why it is still open, and what would settle it)

**1. The single missing lemma.** By L2 the problem is equivalent to

> (*) there are K and c > 0 such that for all n, t, at least c·t of the integers `m ∈ (n, n+t]` have `s_t(m) ≥ t/K`.

- YES ⟺ (*); NO ⟺ (*) fails for every K.
- A necessary weakening, also open: the same with threshold `t^θ` for some fixed `θ ∈ [0.393, 1)`.
- What is provable:
  - `θ < 0.393`: linear, by the sieve (L5);
  - `θ = 1/2`: `≫ t·log log t/log t` (L6), `≫ t/√log t` (L6', sketch only), and the explicit bound `≥ 0.18t` for t ∈ {400, 1600, 6400, 10^5, 10^6} (L6' table);
  - threshold `t/K`: nothing linear.

**2. Why the standard tools stop.**
- Sieve bounds (L5) count, value by value, how many m can have a small smooth part. They are blind to how the residue classes are arranged, and their total exceeds t once `θ > 1 − e^{−1/2}`.
- The log-mass identity (L3) is compatible with o(t) bad positions, because n is unbounded and one position can carry any amount of mass. Near-coprimality of the bad positions only gives `√(t log K/log t)` (dead end 1).
- Incidence (Kakeya-type) counting for the lines `S_d` (L6, L6') works only while pairs of lines are rare. That forces `d ≈ √t` and caps the method at about `t/√log t` (c). For threshold `t/K` the lines have length ≤ K, and the same counting gives O(K²).
- Pure counting constraints can be satisfied with bad density → 0 (dead end 3). So any proof has to use the arithmetic of the arrangement.

**3. What a NO construction would have to do.** By L2 and L3, for every K: all but o(t) positions have `s < t/K`, and o(t) positions absorb at least `t(log K − 1)` of log-mass.

The optimisers do this at a constant level. At t=2000:
- 30% of positions are garbage, made of stacked big-prime lines;
- unstacked multiples of mid-size primes are 34–44% bad, against 44–55% for random n (all multiples: the optimiser is worse than random, 74–84% against 70–76%);
- f/t is 0.3815, against 0.640 for random n.

The best ratio keeps falling with t (0.435, 0.420, 0.3815 at t = 200, 400, 2000; Martini's 0.406 … 0.382 for t = 500 … 16000), but slowly. (c) `a + b/log t` with `a ≈ 0.26` fits my three points; with three points this means little. My t=4000 run (0.404) was short and is worse than Martini's 0.391, so it says nothing about the limit.

**4. What would settle it, and the cost.**
- *The concrete missing piece* is a linear "Kakeya bound for progressions with prime differences": for all residues `a_p`, `|∪_{√t<p<t} {i < t : i ≡ a_p (mod p)}| ≥ c·t`.
  - Equivalently, a subset of `[0,t)` that misses a whole residue class modulo every prime in `(√t, t)` has size at most `(1−c)·t`.
  - This is a sieve problem with one class removed per prime, all moduli above `√t`. That is exactly where the large sieve and Selberg's sieve give nothing (and Gallagher's larger sieve too), so it needs a new idea.
  - Even this would only give the `θ = 1/2` statement.
- *For (\*)* one would also need a multi-scale version (thresholds `t/K`): a recursion over the sub-windows of each line that does not lose `√(log log t)` per scale (dead end 2).
- *A disproof* needs an explicit multi-scale residue construction, with bad fraction → 0 at every threshold `t/K`.
- *Computation* cannot prove either direction, since it only gives upper bounds at fixed t. It can test plausibility:
  - long Problem-K and threshold-√t anneals at `t ≥ 10^5`: is the minimal density bounded below?
  - f-anneals at `t = 8000–32000` with hours of CPU: does f/t keep falling below 0.38, and how fast?

## 7. Changes after the review (2026-12-28)
Every fix asked for in REVIEW.md is done:
1. §4 and §6.3: the random-n comparison is now like for like (34 vs 44 %, 44 vs 55 % for unstacked multiples). code/subwin.py prints both comparisons; output in data/subwin_2000.txt.
2. Dead end 1 is stated with `g(m) = gcd(m, M_t)`; the version with s(m) was false.
3. L5: "the method gives linear counts only for θ < 0.393"; nothing is proved for larger θ.
4. code/kakeya.c writes its best residues; code/kcheck.py recounts them (data/kcheck.txt). Problem K values in §5 are now the saved ones; the unsaved first-run values are not claimed. The t = 10^7 line of L6 is now in data/bonferroni.txt.
Also: the list of earlier work at the top was re-checked against the EPAD page and every attempt linked from it.
Final referee pass (2026-12-28): added the credits for Davis's notes, the asymptotic bound `c ≤ 1 − log 2` (Pr_Huang, via Davis), Öztaş and Yi Yu at the top, and the scan code/smallheight.py (data/smallheight_2000.txt).
