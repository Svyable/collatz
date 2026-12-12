# Kill ledger — job 106: the detour-chooser needs unbounded lookahead

**Job:** 106 (kill-list batch 2). **Branch:** `research/backward-k106-unbounded-lookahead`.
**Replay:** `replay.py` (exit 0, ~0.7 s) + `replay.log`. **Lean slice:** `K106.lean`
(core-only, no Mathlib; B = 1, 2 instances by `decide`).
**Status:** arithmetic replay + written proof. Not merged. No #30/Collatz claim.

## Exact quantified claim (KILLED)

> **(Bounded lookahead)** `∃ B, ∀ live u, ∃ detour (i, j, m) with max(i, j) ≤ B.`

A *detour* for `u` is `(i, j, m)` with `0 < m < u` and `T^i(u) = T^j(m)`,
`T` the shortcut map `T(n) = n/2` (`n` even), `(3n+1)/2` (`n` odd).
"Lookahead" of a detour is `max(i, j)`: how far ahead (forward clock `i`,
inverse clock `j`) the chooser must look.

**Verdict: FALSE for every B. No uniform lookahead bound exists.**

## Symbolic obstruction

For every `B ≥ 1`, let `n_B` be the smallest positive `n` with

- `v₂(n+1) = B` (i.e. `n ≡ 2^B − 1 mod 2^(B+1)`), and
- `v₃(n) ≥ B` (i.e. `3^B ∣ n`).

CRT gives such an `n` for every `B` (moduli coprime). Then:

1. `n_B` begins with exactly `B` consecutive odd steps: `T^r(n_B)` is odd
   for `r < B` and `T^B(n_B)` is even, since `v₂(T^r(n)+1) = B − r`.
2. **Pure-climb debt lemma** (written proof in the 3-adic-shadow /
   pure-climb-barrier notes; not Lean-certified): if `m < n` reaches the
   `r`-th climb endpoint `T^r(n)` (`r ≤ B`) on a prefix with `t` odd steps,
   then `t > r + v₃(n) ≥ B`.
3. Any detour with `max(i, j) ≤ B` meets the orbit of `n_B` at `T^i(n_B)`
   with `i ≤ B` — a climb endpoint (or `n_B` itself, `r = 0`). Its inverse
   prefix has `t ≤ j ≤ B` odd steps. By (2), `t > B ≥ t`: contradiction.

Hence `n_B` has **no detour with max-clock `≤ B`**, for every `B`.
The chooser's required lookahead is unbounded as a function of the input.

## Smallest instances (replay, exact)

| B | n_B | v₂(n+1) | v₃(n) | steps to 1 | D(n_B) | first winning detour |
|---|-----|---------|-------|------------|--------|----------------------|
| 1 | 9 | 1 | 2 | 13 | 2 | i=2, j=0, m=7, point 7 |
| 2 | 27 | 2 | 3 | 70 | 59 | i=59, j=1, m=15, point 23 |
| 3 | 135 | 3 | 3 | 28 | 7 | i=7, j=1, m=57, point 86 |
| 4 | 2511 | 4 | 4 | 59 | 6 | i=6, j=5, m=1255, point 3179 |
| 5 | 8991 | 5 | 5 | 91 | 9 | i=9, j=1, m=8535, point 12803 |
| 6 | 63423 | 6 | 7 | 143 | 18 | i=18, j=1, m=28573, point 42860 |

`D(u)` = minimum `max(i, j)` over all detours of `u` (exact, exhaustive
search; finite because every `n_B` reaches 1, so `m = 1, j = 0` always works).
`D(n_B) > B` for every `B` — the replay checks this directly (no detour
within `B`, exhaustive over all `m < n_B` and `i, j ≤ B`), and the debt
lemma is the written proof lifting it to all `B`.

Sharpest single instance: **B = 2, n = 27, D = 59.** The winning detour
`(i=59, j=1, m=15, point 23)` starts after a 59-step prefix while the
bound was 2. Note `D(n_B)` is *not* monotone in `B` (2, 59, 7, 6, 9, 18):
the lookahead needed is unbounded across the family, not monotone in `B`.

## Precision note: what "unbounded" means here

Unboundedness **across inputs** (no uniform `B`), not within a fixed input.
For a fixed `u` that reaches 1, a winning detour always exists
(`m = 1, j = 0, i` = steps to 1), so per-input lookahead is finite
whenever Collatz holds at `u`. A `u` with *no* winning detour at any depth
would be a Collatz counterexample; no such `u` is exhibited here, and none
is claimed.

## Which broader routes survive

- **KILLED:** any detour-chooser design assuming a uniform lookahead bound
  (a fixed `B` that works for all live `u`). M16 as a bounded-search
  decision procedure is dead: a chooser examining only prefixes up to a
  fixed depth cannot be complete.
- **SURVIVES:** the detour-chooser program itself, with input-dependent
  lookahead. The natural next question is whether the required lookahead is
  bounded by a function of the input's valuations (e.g. lookahead ≤
  `f(v₂(n+1), v₃(n))`): the CRT family shows the bound must grow with `B`,
  but does not rule out a valuation-dependent bound. This is job 111's
  territory (contraction families beyond the `4^k` seeds) and job 120's
  (decidability of the per-input search).
- **UNTOUCHED:** variable-depth methods generally (the detour exists, just
  later), smaller-orbit coalescence, the atlas/obstruction program, and the
  StepOn integration. The kill is about the *chooser's bound*, not about
  whether detours exist.

## What is proved how

- **Arithmetic replay** (`replay.py`, exit 0): CRT representatives,
  valuations, orbits reaching 1, exhaustive no-detour-within-`B` check,
  exact `D(n_B)` and first winning witnesses, for `B = 1..6`.
- **Written proof:** CRT construction + debt lemma ⇒ no detour within `B`
  for *every* `B` (the replay covers `B ≤ 6`; the argument is uniform).
  The debt lemma itself is written-only (3-adic-shadow / pure-climb-barrier
  notes); the replay verifies its *consequence* (no detour `≤ B`) directly
  and exhaustively on `B = 1..6`, not the lemma.
- **Lean:** `K106.lean` certifies the `B = 1, 2` instances core-only
  (`hasDetourWithin 9 1 = false`, `hasDetourWithin 27 2 = false`, plus the
  two first-winning witnesses) by `decide`. The general-`B` statement is
  not in Lean (it needs the debt lemma).
