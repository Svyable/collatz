# PIECES.md — Collatz piece ledger (scale-up)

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
certification coordinator — do not duplicate them. The 5 Collatz-gap matrix
cells are a coarser attack — these pieces are finer sub-lemmas, not rewrites
of the cells. No Principia work: the `(2;1,4)` profile is undefined and
blocked at Phase 1. No flagged content: the postprint PP-0008 clone, the
1218 worktree, and the erdos-1168 clone are off-limits — use the
`Engine.lean` pins and the math in this ledger only.

## Notation (from `Collatz/Engine.lean`)

`T` = shortcut map; `n = 2^r·u − 1`, `u` odd, `r ≥ 1`; `g = v₂(3^r·u − 1)`;
`h = v₂(3^(r−1)·u − 1)`, `3^(r−1)·u − 1 = 2^h·w`, `w` odd; `k = ⌊(h−2)/2⌋`;
chain collapse `T^{r+1+2j}(n) = 1 + 3^{j+1}·2^{h−1−2j}·w` for `j ≤ (h−2)/2`;
exit point `y_k = 2m+1` with `m = 3^{k+1}·w` (when `h` even, `k = (h−2)/2`);
odd-h meeting `T^{r+2k+4}(n) = T(m)` via `T³(4m+1) = T(m)`; naive no-go
`T(m) < T³(2m+1)` for odd `m` (already certified in `Collatz/Certified.lean`).

## Leverage ranking

- **Rank 1** — decides or directly constrains the second meeting identity.
- **Rank 2** — the cycle-side payoff, or a flagged-unproved formula.
- **Rank 3** — structural pieces the rest of the engine stands on.
- **Rank 4** — assembly / conditional on other pieces landing.

## Area A — Second meeting identity (the frontier; h even, y_k = 2m+1, g(y_k) = 1)

| ID | Piece | Rank | Wave | Status | PR |
|---|---|---|---|---|---|
| A1 | Exact orbit of `y_k = 2m+1`, steps 0–3, `m` odd: `T(y_k) = 3m+2`, `T²(y_k) = (9m+7)/2`, `T³(y_k)` split by `m mod 4` | 1 | 1 | OPEN | — |
| A2 | `T³(y_k)` case `m ≡ 1 (mod 4)`: exact formula + parity of the result | 1 | 1 | OPEN | — |
| A3 | `T³(y_k)` case `m ≡ 3 (mod 4)`: exact formula + parity of the result | 1 | 1 | OPEN | — |
| A4 | 4-step meeting candidate: `T⁴(y_k) =? T(m)` or `T²(m)` — certify the identity for a residue class or prove impossibility | 1 | 1 | OPEN | — |
| A5 | 5-step meeting candidate (same pattern as A4) | 1 | 1 | OPEN | — |
| A6 | 6-step meeting candidate (same pattern as A4) | 1 | 1 | OPEN | — |
| A7 | General `t`-step meeting search: bounded replay over `t ≤ T_max`, `m mod 2^s`, classifying which `(t, residue)` pairs can meet `T(m)`; survivors become candidate identities, the rest a certified obstruction table | 1 | 1 | OPEN | — |
| A8 | Alternative witness: meeting with `T^s((m−1)/2)` (the coalescence partner), split by `s` | 1 | 2 | OPEN | — |
| A9 | Alternative witness: meeting with `T^s(m')`, `m' = 3^k·w` or `3^{k+1}·w ± 1` — candidate search | 1 | 2 | OPEN | — |
| A10 | Valuation of the `y_k` orbit: the halving-count sequence after `y_k`; the next climb length and next halving structure forced by `g(y_k) = 1` | 1 | 1 | OPEN | — |
| A11 | Parity-forcing: `g(y_k) = 1` ⟹ exact residue condition on `m` (from `m = 3^{k+1}·w`) | 1 | 1 | OPEN | — |
| A12 | No-early-meeting obstruction: no meeting `T^t(y_k) = T^s(m)` for `t ≤ 3`, all `s` (extends the certified naive no-go) | 1 | 1 | OPEN | — |
| A13 | Self-meeting / cycle detection: classify `T^t(y_k) = T^s(n)` for `s < r+1+2k` (a meeting with `n`'s own earlier orbit would be a cycle) | 2 | 2 | OPEN | — |
| A14 | **Second-meeting statement pin**: exact `Prop` for the second meeting identity (witness + step counts as parameters), the even-exit analogue of `oddMeetingStatement` — spec first, discharged by A4–A9 or falsified by A12–A13 | 1 | 1 | OPEN | — |

## Area B — Cycle-side closure (our cycle side only; no Principia)

| ID | Piece | Rank | Wave | Status | PR |
|---|---|---|---|---|---|
| B1 | Least element of a nontrivial cycle has `g = 1` (minimality applied to cycle minima) | 2 | 1 | OPEN | — |
| B2 | Cycle minimum lies in the low-orbit envelope of a least nonterminating origin, or is itself one — formalize the reduction | 2 | 1 | OPEN | — |
| B3 | Chain collapse applied to cycle elements: every `g = 1` cycle element lies on a `(1,1)`-chain; classify cycle elements by chain position | 2 | 1 | OPEN | — |
| B4 | A nontrivial cycle contains an element with even-`h` exit, or its negation is bottled (parity argument on the cycle's `h`-values) | 2 | 2 | OPEN | — |
| B5 | If a cycle contains `y_k` with `g(y_k) = 1`, the second meeting identity (A14, once proved) forces a smaller cycle element — contradiction (conditional on A14) | 2 | 2 | OPEN | — |
| B6 | No cycle of small length: no 1-, 2-, 3-cycles via the `(1,1)`-chain structure, in this engine's vocabulary (bounded replay + uniform lemmas) | 3 | 2 | OPEN | — |
| B7 | Low-clock classification: least-origin candidates with `r ≤ 7` by residue (bounded replay + uniform lemma per `r`) — our engine's analogue of the low-clock callback | 3 | 2 | OPEN | — |
| B8 | Cycle-side assembly: exact `noNontrivialCycle` `Prop` in engine vocabulary + the reduction from A14+B1–B5 to it (written derivation first, Lean when A14 lands) | 2 | 3 | OPEN | — |

## Area C — Envelope extension

| ID | Piece | Rank | Wave | Status | PR |
|---|---|---|---|---|---|
| C1 | Envelope range split: odd orbit points `x` with `n ≤ x < n + (n+1)/2` vs the upper half — `g = 1` in each half (two lemmas) | 3 | 2 | OPEN | — |
| C2 | Envelope boundary: exact behavior at `x = 2n+1` (included/excluded, pinned) | 3 | 2 | OPEN | — |
| C3 | Second envelope: the envelope applied twice (orbit points of orbit points) — the iterated constraint | 3 | 2 | OPEN | — |
| C4 | Envelope + chain collapse: an envelope point's own collapse forces its `h` parity; classify | 3 | 2 | OPEN | — |
| C5 | Envelope lower bound: the descent side — nonterminating orbit points below `n` | 3 | 3 | OPEN | — |
| C6 | Envelope assembly: `envelopeStatement` discharged from `minimalityStatement` + coalescence (depends on the certification ports landing) | 4 | 3 | OPEN | — |

## Area D — Second-block structure

| ID | Piece | Rank | Wave | Status | PR |
|---|---|---|---|---|---|
| D1 | The block after `y_k`: exact formula for the climb following `y_k`'s single halving (its `r'`, `u'`, `g'`) | 2 | 2 | OPEN | — |
| D2 | Second-block `g'` classification: `g' = 1` vs `g' ≥ 2` (if `≥ 2`, coalescence kills it as least origin — uniform lemma) | 2 | 2 | OPEN | — |
| D3 | Second-block chain collapse: the `(r', u')` collapse applied at the second block | 3 | 2 | OPEN | — |
| D4 | Two consecutive `(2,1)` blocks: `G²` formula and the `ℓ` bound for the double chain | 3 | 2 | OPEN | — |
| D5 | Second-block meeting: the orbit of the second block's exit meets a smaller origin — sibling of A14 | 1 | 2 | OPEN | — |

## Area E — g=1 residue/profile structure

| ID | Piece | Rank | Wave | Status | PR |
|---|---|---|---|---|---|
| E1 | `n ≡ 123 (mod 256)` elimination, generalized: the elimination argument as a uniform lemma (any residue class with the same `(r, u, g)` signature) | 3 | 2 | OPEN | — |
| E2 | Residue classes mod 512: extend the elimination pattern (bounded replay to find eliminable classes + uniform proof per class pattern) | 3 | 3 | OPEN | — |
| E3 | Residue classes mod 1024: same as E2 at the next modulus | 3 | 3 | OPEN | — |
| E4 | Residue table mod 256: complete classification of least-origin residues (eliminated vs surviving, with the reason each survivor survives) | 3 | 2 | OPEN | — |
| E5 | Profile structure: which `(r, h)` pairs a least origin can have (parity/mod constraints on `h` from `3^{r−1}·u − 1`) | 2 | 2 | OPEN | — |
| E6 | `u`-modular constraint: `u mod 2^s` vs `g = 1` — exact modular conditions | 3 | 3 | OPEN | — |

## Area F — G-chain compression

| ID | Piece | Rank | Wave | Status | PR |
|---|---|---|---|---|---|
| F1 | G-chain maximal length `ℓ = ⌊(v₂(x+5)−1)/3⌋`: prove the maximality formula (flagged unproved in `ENGINE.md`) | 2 | 1 | OPEN | — |
| F2 | Contracting chains: `ℓ` bound + value formula for contracting G-chains | 3 | 2 | OPEN | — |
| F3 | Expanding chains: the expanding short-block chain compression | 3 | 2 | OPEN | — |
| F4 | G-chain assembly: two-climb block compression as a uniform lemma over all chain lengths, with `ℓ` pinned | 3 | 3 | OPEN | — |

## Area G — Minimality constraints

| ID | Piece | Rank | Wave | Status | PR |
|---|---|---|---|---|---|
| G1 | Climb uniqueness: `n = 2^r·u − 1` with `u` odd, `r ≥ 1` is unique (flagged pending in `ENGINE.md`) | 3 | 1 | OPEN | — |
| G2 | Minimality assembly: `minimalityStatement` discharged from `coalescenceStatement` (depends on the certification ports landing) | 4 | 3 | OPEN | — |
| G3 | Least-origin descent: from any nonterminating `n`, iterated `(n−1)/2` descent terminates at a least origin with `g = 1` (well-founded descent lemma) | 3 | 2 | OPEN | — |
| G4 | Least origin residues: exact small-modulus constraints on the least origin | 3 | 3 | OPEN | — |

## Area H — Chain-collapse sub-identities

| ID | Piece | Rank | Wave | Status | PR |
|---|---|---|---|---|---|
| H1 | Collapse step: `1 + 3^a·2^b·w ↦ 1 + 3^{a+1}·2^{b−2}·w` in two steps, as a standalone Lean lemma | 3 | 1 | OPEN | — |
| H2 | Collapse boundary: the formula at `j = (h−2)/2` (the exit point `y_k = 2m+1`) as a standalone lemma | 3 | 1 | OPEN | — |
| H3 | Collapse base case: `j = 0` (the first block) as a standalone lemma | 3 | 1 | OPEN | — |
| H4 | Collapse induction: the induction step assembling H1 over the `j`-range (the induction skeleton of `chainCollapseStatement`, separated from the arithmetic) | 3 | 2 | OPEN | — |

## Count

51 pieces: A 14 · B 8 · C 6 · D 5 · E 6 · F 4 · G 4 · H 4.
Wave 1: A1–A7, A10–A12, A14, B1–B3, F1, G1, H1–H3 (21 pieces, 10 burners).
Wave 2: the rest of A/B/C/D/E/F/G/H as wave 1 unlocks them. Wave 3: assemblies
(B8, C6, F4, G2) once their dependencies land.

## Piece file layout

Each piece lands as `Collatz/Scaleup/<ID>.lean` on its own branch
`research/scaleup/<ID>`, with one `import Collatz.Scaleup.<ID>` line added to
`Collatz.lean` (alphabetical position). Merges are sequential, so import-line
conflicts resolve one at a time. No burner touches another piece's file.
