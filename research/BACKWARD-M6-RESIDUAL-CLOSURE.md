# Backward Method 6 — backward closure of Residual11 (Collatz)

Date: 2026-12-10. Status: **computational evidence, NOT a Lean-certified reduction.**
No Lean theorem is claimed. Residual11 is NOT claimed certified (its independent
compilation/axiom audit is still pending elsewhere). Reproduce with:
`python3 scripts/backward_m6_residual_closure.py /path/to/TriplingMersenneSupport.lean`
(input: PrincipiaMathOrg/collatz-low-clocks @ `11eed2df36508618af4ec2a3df933af752e8d6d2`;
decoded rays SHA-256-verified `43684ded…1e5`). Runtime ~80 s, stdlib only.

## Verdict

**CLOSED in-window; OPEN out-of-window.** On the 13 adjacent progressions, window
t < 2000 (269 live cases: 47 paid, 222 survivors), the forward-descent closure
BC-F removes **222/222 survivors** (220 at horizon F = 200, all 222 at F = 500),
so R_new is empty in-window. The strictly-backward mechanisms remove almost
nothing: BC-L 0/222, BC-S 2 single cases, BC-G 0/222. Out of window there is no
uniform step bound proved — each further b needs its own (j, u) certificate,
computable the same way.

## Definitions (source-pinned)

- Profile family B = 10 + 144k; Q(P, c) := P c ↔ P (9c−1); StepOn R asks Q(B)
  for B ∈ S ∩ R from Below at B (Q(c) for 0 < c, c % 9 = 1, V(c) < B;
  V(c) = c if c ∈ S else 1769481c). (`OneFamilyResidual.lean`,
  `TriplingOneFamilySparseRequests.lean`.)
- Residual11(B) := Residual4(B) ∧ ¬Class11(B); Residual4(B) := test4(B/144) = false.
  Class11 needs j ≡ 386 (mod 19683) on b(j) = 3178 + 4608j — none of the 269
  live cases satisfy it, so Residual11 = Residual4 here.
- Paid labels: P(u) ↔ P(1) for 196609u ≤ B, from Below at B (`interval`).
  Labels P(x) ↔ P(T^j(x)) for any j (`labels`).
- AdjacentPaid = the 47 paid b(j) (b ∈ S ∩ Residual11, b₀ ∈ S). GateFree =
  {81,044,074 (j=17,587), 112,396,906 (j=24,391)} (PR #11). The falsification
  (j=640: B=2,952,298 ∈ S ∩ Residual11, B₀=276,778 ∉ S) caps the paid set at
  exactly these: no universal transfer, so no survivor's b₀ may be counted paid.

## Replay (exact, all assertions pass in the script)

- Live S(b) on the 13 progressions: 269; paid 47; survivors 222 — per-progression
  counts identical to `rank-gate-set-difference-2026-12-10.md`.
- test4 replay (forwardCheck + bank + shortAncestor/search at depth 31, forward
  sweep cross-checked against an independent backward-BFS implementation of
  Lean's `search` on 4 cases, both arms): test4 = False on all 222 survivors;
  bank = False everywhere in-window.
- BC-L (backward label search, depths 40–128, forward sweep): **0/222 removed.**
  Reason (verified, not conjectured): b ≡ 1 (mod 9) blocks the odd-preimage
  chain — the first odd step from 2b gives (4b−1)/3 ≡ 1 (mod 3), so the chain
  breaks after one odd step and no paid label (≤ b/196609) is reachable
  backward within 128 steps.

## Per-progression table (222 survivors)

| progression | surv | BC-L ≤128 | BC-S ≤64 | BC-G ≤64 | BC-F F=200 | BC-F F=500 | reason |
|---|---|---|---|---|---|---|---|
| 7+8t | 0 | — | — | — | — | — | IRRELEVANT: no live cases in window |
| 5+16t | 14 | 0 | 0 | 0 | 13 | **14** | all removed by BC-F@500; straggler j=4341 needs arm-2 213 steps |
| 24+32t | 37 | 0 | 0 | 0 | 37 | **37** | BC-F@200 |
| 9+32t | 2 | 0 | 0 | 0 | 2 | **2** | BC-F@200 |
| 0+64t | 26 | 0 | 0 | 0 | 26 | **26** | BC-F@200; incl. falsification case j=640: arm1 (42→10), arm2 (64→11), bound 15 |
| 1+64t | 22 | 0 | 1 case | 0 | 22 | **22** | BC-F@200; BC-S also removes j=62785 (see below) |
| 112+128t | 39 | 0 | 0 | 0 | 39 | **39** | BC-F@200 |
| 4+128t | 1 | 0 | 0 | 0 | 1 | **1** | BC-F@200 |
| 17+128t | 2 | 0 | 0 | 0 | 2 | **2** | BC-F@200 |
| 16+256t | 23 | 0 | 1 case | 0 | 23 | **23** | BC-F@200; BC-S also removes j=413200 (see below) |
| 100+256t | 1 | 0 | 0 | 0 | 1 | **1** | BC-F@200 |
| 246+256t | 51 | 0 | 0 | 0 | 50 | **51** | all removed by BC-F@500; straggler j=413430 needs arm-2 211 steps |
| 241+256t | 4 | 0 | 0 | 0 | 4 | **4** | BC-F@200 |

Max steps used at F=500: arm 1: 177; arm 2: 213. Every certificate (j, b,
arm-1 steps/u, arm-2 steps/u) is listed in `research/backward-m6-certificates.tsv`
(222 rows) and was re-verified with independent fresh code (222/222 pass).

## The two BC-S cases (backward sparse-node route; subsumed by BC-F)

Both have an S-node y < b in the depth-64 backward tree of b, with Q(y)
available from Below at b, and arm-2 pair coalescence:

- j=62785 (1+64t), b=289,316,458: y=222,483,466 ∈ S (ray #651, t=22,
  source 11,732,527); y→b in 44 shortcut steps; forward orbits of 9b−1 and
  9y−1 meet at 20 (165 / 106 steps).
- j=413200 (16+256t), b=1,904,028,778: y=1,878,401,242 ∈ S (ray #0,
  t=13,044,452, source 7,513,604,967); y→b in 19 steps; orbits of 9b−1 and
  9y−1 meet at 26 (145 / 115 steps).

Both are also removed by BC-F@200 (their coalescence points 20, 26 are paid
labels), so BC-S adds nothing beyond BC-F. No other survivor has an S-node
< b in its depth-64 backward tree (2,858 nodes < b seen across the D=48,64
scans; the earlier small-sample mod-4 regularity is FALSE — 118 counterexamples
— so there is no modular obstruction, only the empirical absence).

## BC-G: 0/222

No backward-tree node (depth ≤ 64) of any survivor equals a gate-free parent,
and the forward orbits of both gate-free parents (5,000 steps) hit no survivor.
The gate-free certificates therefore remove nothing further here — their value
is the two standalone witnesses, not closure.

## Why BC-F works (and why test4 misses it)

test4's `forwardCheck` caps the forward horizon at log2(B)+2 ≈ 32 steps, and
its `search`/`shortAncestor` caps the backward horizon at log2(B)+1 ≈ 31 steps.
Both horizons are Principia's chosen finite bounds, not mathematical limits:
the underlying lemmas (`labels`, `interval`, `pays_forward`) hold for ANY
finite step count — the certificate is the explicit (j, u) pair. Both arms of
every in-window survivor descend to a paid label (≤ b/196609) within 213 steps,
so Q(b) follows from Below at b in every case. The falsification is untouched
by this: BC-F never uses the transfer (no b₀ anywhere); it pays each arm
directly from Below at b.

## What is NOT claimed

- No Lean theorem, no certified reduction: the per-case (j, u) certificates
  are Python-level finite checks. A Lean certification would formalize one
  `q_of_descent`-style lemma plus 222 explicit orbit evaluations; not attempted
  here (VM constraints; kernel `decide` on 500-step orbits is out of scope).
- Residual11 itself is NOT claimed certified; StepOn Residual11 is NOT claimed
  proved — only its 222 in-window instances are discharged, each conditionally
  on Below at its own b (exactly what StepOn asks).
- No uniform bound: max steps 213 in-window is a measurement, not a theorem.
  A survivor outside the window could need arbitrarily many steps, or none
  (a genuinely divergent arm would break BC-F — that would be a counterexample
  to Collatz, not a gap in this method).

## Files

- `scripts/backward_m6_residual_closure.py` — decoder + replay + BC-L/BC-F/BC-S/BC-G.
- `research/backward-m6-certificates.tsv` — all 222 BC-F@500 certificates.
- `research/BACKWARD-M6-RESIDUAL-CLOSURE.md` — this record.
