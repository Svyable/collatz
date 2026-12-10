# PIECES.md — Collatz piece ledger (scale-up), v2 — revised after matrix completion

The exploded engine (`ENGINE.md`) decomposed into single-lemma pieces. A piece
is DONE only when it is **Lean-certified** (exit 0, zero sorry, standard
axioms only, with a certification trace on its PR) or, for written work, a
**written derivation with an exact replay** — and **MERGED** into this repo.
A bounded search standing in for a theorem is not a piece: each piece must
eliminate its uniformity gap (a uniform identity, or a certified obstruction
that bottles exactly what fails).

**Merge-spark loop:** every certified piece lands as a PR and merges under the
tap rule (green + mergeable + certified). After each merge this ledger and
`ENGINE.md` update, and the newly unlocked pieces become attackable. Work in
waves; wave 1 is assigned below. Builds are sequenced — written/replay work
runs in parallel, Lean builds run one or two at a time.

**Boundaries (do not cross):** the 7 PP-0008 certification ports belong to the
certification coordinator — do not duplicate them. No Principia work: the
`(2;1,4)` profile is undefined and blocked at Phase 1. No flagged content:
the postprint PP-0008 clone, the 1218 worktree, and the erdos-1168 clone are
off-limits — use the `Engine.lean` pins and the math in this ledger only.
The Erdős park is complete and untouched (460 L1, 514 L1, 855 c, 985 L0,
820 L2 — do not touch).

## Notation (from `Collatz/Engine.lean`)

`T` = shortcut map; `n = 2^r·u − 1`, `u` odd, `r ≥ 1`; `g = v₂(3^r·u − 1)`;
`h = v₂(3^(r−1)·u − 1)`, `3^(r−1)·u − 1 = 2^h·w`, `w` odd; `k = ⌊(h−2)/2⌋`;
chain collapse `T^{r+1+2j}(n) = 1 + 3^{j+1}·2^{h−1−2j}·w` for `j ≤ (h−2)/2`;
exit point `y_k = 2m+1` with `m = 3^{k+1}·w` (when `h` even, `k = (h−2)/2`);
odd-h meeting `T^{r+2k+4}(n) = T(m)` via `T³(4m+1) = T(m)`; naive no-go
`T(m) < T³(2m+1)` for odd `m` (already certified in `Collatz/Certified.lean`).

## The synthesized shape of the gap (all five matrix cells converge)

The gap after the coalescence identity (`6cce04ff`) and the collapse
(`723090fa`) is an **INFINITE DYADIC VALUATION TREE** with runs contracted
into single edges. Nodes are residue classes `(r, u mod 2^M)`; children are
the next valuation (`h`, then `s`, then `g′`, then the next block's `h′`…);
each child takes about half the parent's mass; death is a bridge/descent
certificate firing, survival is an infinite path of coin flips. The tree is
**SELF-SIMILAR** — every exit block is again a `g = 1` block — so no fixed
finite horizon closes it.

## DONE — matrix cells (do NOT re-derive; port them — see P1–P5)

| Cell | Result | Evidence |
|---|---|---|
| 1 — even-valuation exit | **M2/R2 second meeting identity PROVED and Lean-certified.** `EvenExit.lean`: exit 0, core-only (`import Init`), Lean 4.36.0, zero sorry/admit/custom axiom, `#print axioms` standard only. M2: for exit `y = 2^s·u'−1` (`s≥2`, `u'` odd, `g'=1`), `g_m = v₂(3^{s−1}u'−1) ≥ 2`, `B = (3^{s−1}u'−1)/2^{g_m}`, `k' = ⌊(g_m−2)/2⌋`, `m' = 3^{k'+1}·B`: if `g_m` odd, `T^{s+1+2k'+3}(y) = T(m')`. R2: if `g_m` even, `T^{s+1+2k'}(y) = 2m'+1` (new exit). The iterated bridge F closes 9,123/9,123 tested instances (6,123 structured + 3,000 random; 0 cycles, 0 runaways; iterations 0–44; max intermediate `w/n` ratio 7.75×10¹¹). Single-M2 is NON-uniform: `m' < n` in only 823/2,070 (40%); smallest obstruction `n = 103` (`r=3,h=2,u=13`): exit `y_k = 175`, `m' = 111 > 103`, exact meeting `T¹²(103) = T(111) = 167`. | PR #39, unsolved-math-lab, branch `research/collatz/gap-sweep/cell-1`, commit `7ed84a4`, OPEN, MERGEABLE |
| 2 — second-block structure | The "second block" is a **2-ADIC STAIRCASE** in `v₂(x−1)`: each `(1,1)` block drops `v₂(x−1)` by exactly 2 and multiplies the odd part by 3 for `k = ⌊(h−2)/2⌋` steps, then turns into a climb of length `s' ≥ 2`. One inequality governs both closing mechanisms: `Δ(r,h) = 2^{r+h} − 3^{r+k}`; odd-h bridge and even-h exit-coalescence exclude `n` iff `Δ·w > 3^{r−1} − 2^r`. Obstruction bottled: remaining hard case is exactly even `h`, exit block `(s',1)`, whose own collapse height `h' ≥ 2` — the analysis recurses into a staircase sequence with no known monotone measure (`n=27` runs 5 stages, sticks at `m=111 > 27`; 239/1667 of the `r=2,h=2` family don't close within 20 stages). `SecondBlock.lean` certified (8 theorems, exit 0, standard axioms). | NO PR opened — staging is the scale-up's merge cadence |
| 3 — low-orbit envelope | **SETTLED.** `E₀ = [n, 2n+1)` is a one-step predecessor trapdoor (`y ↦ (y−1)/2` sends exactly `E₀` below `n`); the tower collapses (depth exactly 1, `no_tower`). Above the window the orbit is a geometric slide, `(y_j − 1) = (3/4)^j (y_0 − 1)`; the G-chain is the upward elevator. Frontier relocates to the slide exits (even-h). `Envelope.lean` certified (8 theorems, exit 0, standard axioms). | NO PR opened — staging is the scale-up's merge cadence |
| 4 — cycle-side constraints | Descent facts transfer to cycle minima verbatim; meeting facts STOP at the basin boundary (`m < n ⟹ m ∉ C`) — a logical fork, not a technique gap. `CycleMin.lean` certified (7 theorems, exit 0, axioms `[propext, Quot.sound]`): C1 master descent lemma, C2 first-block table, C4 `r=2⟹h≤3` / `r=3⟹h≤5`, C5 `n ≢ 123 (mod 256)` transfers, C6 NEW G-chain exit valuation 1 excluded by pure descent for `ℓ∈{1,2}`. Bottled obstruction: the missing lemma ("basin minimum lies on the cycle") is FALSE as stated (witness `n=11`, `T(7)=11`). | PR #36, unsolved-math-lab, branch `research/collatz/gap-sweep/cell-4`, commit `b42e42b`, OPEN, MERGEABLE |
| 5 — residue/profile structure | The `g = 1` frontier is the infinite dyadic valuation tree (see shape above). Depth-8 census: 1,839/131,072 = 1.40% live; live fraction grows with `r` (0.53% at `r=2` → 23.44% at `r=12`); 47 live residue classes mod 1024. `r = 2` sharp: frontier exactly `n ≡ 27 (mod 32)` with exit `g′ = 1`. `r = 3`: `h ∈ {2,4}`. `Cell5.lean` certified (9 theorems, exit 0, standard axioms). Next lemmas: odd-h meeting identity `T^{r+2k+4}(n) = T(m)` (all ingredients in hand); even-h one-halving exit bridge (hardest surviving cell). | PR #37, unsolved-math-lab, branch `research/collatz/gap-sweep/cell-5`, OPEN |

Corrections: the PP-0008 note is in `Svyable/postprint` PR #12 (NOT
formal-papers-2026). The PP-0008 certification track is now a lake project
(`~/workspace/collatz/pp0008-cert/`). unsolved-math-lab CI is broken
repo-wide (jobs die in 2–3s) — PRs #36/#37/#39 are red for infrastructure,
not content; local verification is the certification evidence.

## The open gap, restated

**Uniform termination of the F-iteration IS the gap.** M2/R2 give the
meeting; the iteration F (odd `g_m` → meet `m'`; even `g_m` → new exit
`2m'+1`) closes every tested instance, but no monotone measure is known and
intermediates balloon enormously (max `w/n` ratio 7.75×10¹¹) before crashing
below `n`. The single-M2 non-uniformity (`m' < n` only 40%) is the
uniformity gap, and the tree's self-similarity is why no fixed finite
horizon closes it.

## Leverage ranking

- **Rank 1** — decides or directly constrains uniform termination of F.
- **Rank 2** — the cycle-side payoff, the staircase/slide frontiers, or a
  flagged-unproved formula.
- **Rank 3** — structural pieces the rest of the engine stands on.
- **Rank 4** — assembly / conditional on other pieces landing.

## Area U — Uniform termination of F (THE top pieces)

| ID | Piece | Rank | Wave | Status | PR |
|---|---|---|---|---|---|
| U1a | **Pin the F-iteration exactly**: the F-step as a Lean function/relation on origins (even-h exit → `y_k` → `g_m` → `m'` or new exit `2m'+1`); the termination proposition (for every least nonterminating origin, F reaches an origin `< n` in finitely many steps). Spec first — no termination proof attempted here. | 1 | 1 | OPEN | — |
| U1b | **The `n = 103` canonical obstruction**: exact F-trace from 103 (exit 175, `m' = 111`, meeting `T¹²(103) = T(111) = 167`) — every stage's `(s, g_m, B, k', m')`, where the iteration finally descends below 103, and what a monotone measure must do on this trace (which measure forms it rules out). | 1 | 1 | OPEN | — |
| U1c | **Candidate measure search**: test candidate monotone measures for F against the 9,123-instance dataset (iterations 0–44, max `w/n` 7.75×10¹¹) — survivors vs killers, with the killing instance named per candidate. A surviving candidate becomes a theorem target. | 1 | 1 | OPEN | — |
| U1d | **First-M2 ballooning obstruction:** explicit infinite structural `r=2,h=2,g=1,g'=1` family with meeting-origin ratio `m'/n > (9/128)(3/2)^(12k+11) → ∞`. No universal multiplicative first-witness bound over this full class. This does **not** exclude a bound with extra least-counterexample hypotheses or solve F-termination. | 1 | 2 | **PARTIAL WRITTEN proof + exact replay (not Lean-certified)**; restricted scope remains OPEN | [#9](https://github.com/Svyable/collatz/pull/9) |
| U1e | **Termination for the `r = 2` family**: F terminates for the `r = 2` frontier (`n ≡ 27 mod 32`, exit `g′ = 1`) — the uniform argument for a restricted family (note: 239/1667 of `r=2,h=2` don't close within 20 stages, so this needs more than a stage count). | 1 | 1 | OPEN | — |

## Area P — Ports of the certified matrix files (do NOT re-derive)

| ID | Piece | Rank | Wave | Status | PR |
|---|---|---|---|---|---|
| P1 | Conditional M2/R2 with exact factor witnesses and step/iterate adapters to `collatzStep`; source replay 9,123 finite tests. Original source: unsolved-math-lab PR #39 at `7ed84a4`. Does **not** assert uniform F termination or bridge from the Engine's valuation definition without the witness assumptions. | 1 | 1 | **CERTIFIED port** (once CI-green merged) | `research/scaleup/P1` |
| P2 | Port `SecondBlock.lean` (cell 2, 8 theorems: staircase + `Δ(r,h)` inequality + bottled obstruction) — locate the file in the workspace (no PR exists), verify firsthand, adapt, land. If it cannot be located, report that; do not re-derive. | 2 | 1 | OPEN | — |
| P3 | Port `Envelope.lean` (cell 3, 8 theorems: trapdoor + `no_tower` + geometric slide) — locate in the workspace (no PR exists), verify firsthand, adapt, land. If it cannot be located, report that; do not re-derive. | 2 | 1 | OPEN | — |
| P4 | Port `CycleMin.lean` (cell 4, 7 theorems: C1/C2/C4/C5/C6 + the FALSE basin-minimum lemma as a falsification) — source: unsolved-math-lab PR #36, `research/collatz/gap-sweep/cell-4`, `b42e42b`. Adapt and land. | 2 | 1 | OPEN | — |
| P5 | Port `Cell5.lean` (cell 5, 9 theorems: census + `r=2` sharp + `r=3` `h∈{2,4}`) — source: unsolved-math-lab PR #37, `research/collatz/gap-sweep/cell-5`. Adapt and land. | 2 | 1 | OPEN | — |

## Area S — Surviving frontier pieces

| ID | Piece | Rank | Wave | Status | PR |
|---|---|---|---|---|---|
| S1 | **Staircase-sequence measure** (cell 2's obstruction): pin the staircase sequence exactly (the `(s, h')` pairs across stages; `n=27` runs 5 stages, sticks at 111; 239/1667 of `r=2,h=2` don't close in 20 stages) — then find a measure for the sequence or bottle precisely what a measure would have to do. | 1 | 1 | OPEN | — |
| S2 | **Slide-exit meetings** (cell 3's relocated frontier): pin the slide-exit meeting problem exactly (slide `(y_j−1) = (3/4)^j (y_0−1)`; even-h exits reached by sliding down) — certify a meeting identity for a slide-exit class or bottle the obstruction. | 1 | 1 | OPEN | — |
| S3 | **Cycle-wide budget** (cell 4's next lemma): the pointwise basin-minimum lemma is FALSE (`n=11`, `T(7)=11`), so the budget must be cycle-wide — a quantity summed over the whole cycle that a meeting must decrease, turning a meeting into a descent. Pin it, test by replay, prove or bottle. | 2 | 1 | OPEN | — |
| S4 | **Odd-h meeting identity, coordination/assembly**: the identity `T^{r+2k+4}(n) = T(m)` is the CERTIFICATION COORDINATOR's port — do NOT open a competing port PR. Assemble the cell-5 ingredients into the exact hypotheses the port needs, verify by hand + replay that they compose, and hand the assembly note to the coordinator. If they don't compose, bottle exactly which side condition fails. | 2 | 1 | OPEN | — |

## Area F/G/H — Retained supporting pieces (still open)

| ID | Piece | Rank | Wave | Status | PR |
|---|---|---|---|---|---|
| F1 | G-chain maximal length `ℓ = ⌊(v₂(x+5)−1)/3⌋`: prove the maximality formula (flagged unproved in `ENGINE.md`; the identity itself is certified). | 2 | 1 | OPEN | — |
| G1 | Climb uniqueness: `n = 2^r·u − 1` with `u` odd, `r ≥ 1` is unique (flagged pending in `ENGINE.md`). | 3 | 1 | OPEN | — |
| H1 | Collapse step: `1 + 3^a·2^b·w ↦ 1 + 3^{a+1}·2^{b−2}·w` in two steps, standalone Lean lemma (supporting the chain-collapse port — coordinate, do not duplicate the port). | 3 | 2 | OPEN | — |
| H2 | Collapse boundary: the formula at `j = (h−2)/2` (exit `y_k = 2m+1`), standalone lemma (coordinate as H1). | 3 | 2 | OPEN | — |
| H3 | Collapse base case: `j = 0`, standalone lemma (coordinate as H1). | 3 | 2 | OPEN | — |
| H4 | Collapse induction: the induction step assembling H1 over the `j`-range (coordinate as H1). | 3 | 2 | OPEN | — |

## Superseded / settled by the matrix (v1 pieces retired — do not attack)

- **A4–A7, A12, A14** (meeting candidates / search / pin): DONE — M2/R2 is
  proved. The question is now uniform termination (U-series), not finding
  the meeting.
- **A1–A3** (exact orbit of `y_k`): demoted to wave-2 supporting lemmas for
  the termination argument.
- **A8–A11** (alternative witnesses / `y_k` valuation): subsumed by the
  F-iteration and the staircase (cells 1–2).
- **A13** (self-meeting): folded into S3 (cycle-wide budget).
- **B1–B3** (cycle-side structure): DONE via `CycleMin.lean` (C1/C2/C4/C5/C6).
- **B4–B5**: folded into S3 (the cycle payoff now runs through the
  cycle-wide budget, not a single meeting).
- **B6** (no small cycles): partially covered by C6 (`ℓ∈{1,2}` exit valuation
  excluded); remainder is wave 2.
- **B7** (low-clock): partially covered by cell 5's `r=2`/`r=3` sharp
  results; remainder is wave 2.
- **C1–C5** (envelope): SETTLED via `Envelope.lean`. **C6** (envelope
  assembly) still open, wave 3, depends on the certification ports.
- **D1–D4** (second block): DONE via `SecondBlock.lean` (staircase + `Δ`).
  **D5** (second-block meeting): folded into S2 (slide-exit meetings).
- **E2–E5** (residue/profile): DONE via `Cell5.lean` (census, `r=2` sharp,
  `r=3`, 47 live classes mod 1024). **E1** (123-mod-256 generalization) and
  **E6** (`u`-modular constraints) still open, wave 2.
- **F2–F3** (contracting/expanding chains): supporting lemmas for the slide;
  wave 2. **F4** (G-chain assembly): wave 3.
- **G2** (minimality assembly): wave 3, depends on the certification ports.
- **G3** (least-origin descent): the F-iteration IS the descent mechanism now;
  folded into U-series. **G4**: done via cell 5.
- **B8** (cycle-side assembly): wave 3, depends on S3 + U-series.

## Count (v2)

5 certified files DONE (33 theorems across cells 1–5) · 5 ports (P1–P5) ·
5 uniform-termination pieces (U1a–U1e) · 4 frontier pieces (S1–S4) ·
6 retained supporting pieces (F1, G1, H1–H4) · 4 wave-2/3 remainders
(E1, E6, B6, B7) · 4 assemblies (B8, C6, F4, G2).
Wave 1: U1a, U1b, U1c, U1e, P1–P5, S1–S4, F1, G1 (15 burners).
Wave 2: U1d, A1–A3, H1–H4, F2–F3, E1, E6, B6, B7.
Wave 3: B8, C6, F4, G2 (assemblies, once dependencies land).

## Piece file layout

Each piece lands as `Collatz/Scaleup/<ID>.lean` on its own branch
`research/scaleup/<ID>`, with one `import Collatz.Scaleup.<ID>` line added to
`Collatz.lean` (alphabetical position). Merges are sequential, so import-line
conflicts resolve one at a time. No burner touches another piece's file.
