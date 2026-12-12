# Detour-chooser (Backward Method 16)

Status: **OPEN with exact obstructions.** The chooser recovers PR #41's
branch-4 detour from the live input alone, finds the sporadic n = 17 return,
and misses exactly where M11 showed no return exists in range. No uniform
depth, residual coverage, priority, or Collatz solution is claimed.

## What this is

PR #41 ("fresh-branch inverse detours", draft #41, head `0b9accb`) chose the
inputs after the detour: it found a detour (OE at r = 2, k = 4, C = 42 → 171)
and then the CRT progression on which it wins. This method inverts the
search: **given a live input, find its detour.** The chooser ranks candidate
detours by the divisibility gate and returns the first one whose odd tail
reaches a smaller companion.

## The gate, as the chooser uses it (Route 2, Lean-certified here)

One-halving n = 2^r·u − 1, h = (3^r·u − 1)/2, p = (3^{r+1}·u − 1)/4,
q_k = 4^k·h + (4^k−1)/3. After a detour word w with d odd letters,
length ℓ, e = 2k−1+ℓ:
    3^d·(x+1) = 2^e·3^r·u − C_w.
C starts at C = 2·(4^{k−1}−1)/3; E: C_w ↦ 2·C_w + 3^d; O: C_w ↦ 2·C_w,
d ↦ d+1. The **tail budget** is V(w) = v₃(2^e·3^r·u − C_w): a further run
of s odd inverses is legal exactly while d + s ≤ V(w). The long-tail gate
is V(w) ≥ r, equivalently 3^r | C_w (when V(w) < r, V(w) = v₃(C_w)).
The bare k = 1 tail (C = 0) has exactly V = r + v₃(u); a detour can in
principle push V higher by cancelling against C_w, but within the searched
bounds none does (best budget never exceeds r + v₃(u) on the misses).

`DetourGate.lean` certifies, with standard axioms only (propext,
Classical.choice, Quot.sound; the chart needs propext, Quot.sound only): the E/O update rules (one-step debt lemmas, in the normalized
C_w form), the word-level invariant (runN/cw by induction), the tail gate
(final integrality implies integrality at every earlier step), and the
long-tail gate (3^r | C_w implies a u exists, ≡ 3 mod 4 and positive, making
an arbitrarily long prescribed tail integral). Route 1 (v₃(C) = v₃(k−1)
via LTE) is NOT Lean-certified here: it needs lifting-the-exponent, which
is not available in bare Lean; it is checked computationally on the spray
range (20 rows, `chooser.py`) and the LTE lemma is a named gap.

## The chart (task a)

PR #41's branch-4 detour, stated as a variable-depth return chart
(the detour's length adapts to the input):
    (48614395, 76527504, 42631167, 67108864, 4, 26),
contracting (42631167 < 48614395, 67108864 ≤ 76527504):
    T^4(48614395+76527504q) = T^26(42631167+67108864q)
      = 82036793+129140163q   (q ≥ 0).
`chart_branch4_detour` in `DetourGate.lean` proves it (step lemmas
reproduced from PR #41's `carry_detour`, same proof, attributed there).
The chooser recovers this detour from the live input n = 48614395 alone:
word E^8·O (seed k = 4) + OE (detour) + O^15 (tail), m = 42631167,
depths 4/26, gate cleared (V = 16).

## Chooser algorithm

Best-first search over detour words from the branch seeds q_k (k = 1..5),
ranked by remaining tail budget V(w) − d (higher first), then fewer
letters, then smaller x. E (doubling preimage) is always legal; O (odd
inverse) is legal iff x ≡ 2 mod 3. At every node the pure odd tail is tried
to its budget; a win is a tail endpoint m with 0 < m < n. Bounds (PR #41
scope): at most 2 extra E's, 18 extra O's after the seed, 60000 nodes.
Plain BFS with the same bounds is run as a baseline; it agrees with
best-first on every input below (win/miss), so the ranking changes the
order, not the outcome, in range. Residual11 targets B = 10+144k use the
general machine from B: 3^d·(x+1) = 2^ℓ·(B+1) − C′, C′₀ = 0, ρ = v₃(B+1),
same ranking. Every win below was verified by direct T-iteration
(`diagnose.py`: 15 in-scope + 5 wide-bound wins, 0 mismatches).

## Hit rate (in-scope bounds)

One-halving: **2/14.** Wins: template n = 48614395 (above) and control
n = 17, word EEOOOO, m = 15, depths n = 3 / m = 6, gate cleared (V = 3) —
M11's sporadic return, recovered. Misses: n = 31, 27, 39, 47 and the whole
r = 1 family (n = 9, 25, 33, 57, 81, 201, 401, 801).

Residual11 (B = 10+144k, k = 0..49 + {500, 20502, 562786, 780534}):
**8/54.** Wins at k = 0, 9, 18, 27, 36, 45, 20502, 780534 — all via the
same word EOEOOO (detour EOE, tail O^3 or longer; smallest m per k in
`detour-chooser-results.json`, e.g. k = 36: m = 1215, depth 9;
k = 20502: m = 1555119, depth 7). Note k = 0, 9, 18, 27, 36 are exactly
M11's e(B) = 4 successes in range.

## Exact obstruction where it fails

**One-halving frontier (all 12 misses).** The bare k = 1 tail needs
s_needed odds to get below n but dies at cap = r + v₃(u); the gap is
1–2 odds, uniformly:

| n | r | v₃(u) | cap | s_needed | closest (bare) | chooser closest |
|---|----|-------|-----|----------|----------------|-----------------|
| 31 | 5 | 0 | 5 | 7 | 63 | 63 |
| 27 | 2 | 0 | 2 | 4 | 55 | 55 |
| 39 | 3 | 0 | 3 | 5 | 79 | 79 |
| 47 | 4 | 1 | 5 | 6 | 63 | 63 |
| 9 | 1 | 0 | 1 | 3 | 19 | 19 |
| 25 | 1 | 0 | 1 | 3 | 51 | 51 |
| 33 | 1 | 0 | 1 | 3 | 67 | 39 (detour) |
| 57 | 1 | 0 | 1 | 3 | 115 | 115 |
| 81 | 1 | 0 | 1 | 3 | 163 | 163 |
| 201 | 1 | 0 | 1 | 3 | 403 | 403 |
| 401 | 1 | 1 | 2 | 3 | 535 | 475 (detour) |
| 801 | 1 | 0 | 1 | 3 | 1603 | 1603 |

Detours do help sometimes (n = 33: 39 vs bare 67; n = 401: 475 vs 535)
but never cross n. Wider bounds (k ≤ 8, E ≤ 4, O ≤ 24) change nothing:
same misses, same closest values (n = 27's budget rises 2 → 3, still
short of s_needed = 4). This is consistent with M11's no-return to
odd depth 40. What is NOT proved: that no detour at any depth wins —
that is M11's open gap (a uniform lower bound on m(s_k, s′)), not closed
here.

**Residual11 misses (46/54 in scope).** The obstruction is a starved
tail budget: no detour within bounds achieves V − d ≥ 3; the longest legal
odd run anywhere is 1–2, and every tail endpoint stays ≥ B (closest = B
itself). The shifted numerator's v₃ never exceeds 1 on any detour (finite
v₃(C′) ≤ 1), so tails die almost immediately. This is a bound artifact
for 5 inputs: widening to E ≤ 6 flips k = 1 (m = 127, depth 14),
k = 8 (m = 543, depth 10), k = 15 (m = 2031, depth 11), k = 22
(m = 1983, depth 12), k = 500 (m = 23679, depth 19) — extended hit rate
13/54. Still missing at E ≤ 6: k = 5 (M11: e = 14, needs still more
odd steps) and k = 562786 (M11: e = None to 16 odd steps). Those two are
the residual Residual11 obstructions.

## Checks and scope

- `python3 chooser.py`: Route 1 computational check (20 rows,
  v₃(C) = v₃(k−1)); gate cross-check (5000 random detour words: invariant
  + tail-budget formula exact); branch-4 chart replay (1000 q values).
- `python3 run_live.py`: the live-input run above; writes
  `detour-chooser-results.json`.
- `python3 diagnose.py`: wide-bound re-runs + independent T-iteration
  verification of all 20 wins.
- `lean DetourGate.lean` (bare Lean, v4.35.0-rc2, `-DwarningAsError=true`)
  + `diff` against `lean-audit.txt` (CI mirrors PR #41's workflow).
- Scope: finite spray k = 1..5, ≤ 2 extra doublings, ≤ 18 extra odds;
  Residual11 k = 0..49 + 4 named k's. No uniform depth, residual
  coverage, priority, or Collatz solution claimed. The work looks beyond
  the seeds independently of the reversible P1 transport (PR #40) —
  read-only, not duplicated. Chart/atlas/locus definitions belong to the
  definition coordinator; the chart tuple notation is used here, not
  redefined.
