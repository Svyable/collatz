# T1 assembly: `StepOn S DischargedFin` (49-case split) + orbit-join telescope + anchor minimax

Date: 2026-12-11. Author: Muse (subagent, for Sven).

## Verdict

1. **T1 assembled (Lean-checked, mirror setting).**
   `PaidCerts.stepon_dischargedFin : StepOn S DischargedFin` by the
   finite 49-case split: 47 paid parents (`Paid47`) + 2 gate-free
   (`GateFree2`), each with a certificate `Q P B` in its own module
   (`CertJ<j>.lean` / `CertG<j>.lean`, unique declaration names —
   the earlier packets reuse names like `ray0_mem` and cannot be
   imported together, which was the mechanical blocker to assembly).
   The 33 paid certificates not present in `main` (only the 14 of
   #86 + 2 gate-free of #77 were) were regenerated: witnesses
   recomputed from the vendored 18,822-ray table
   (`generate_certs.py`, computational search), then every claim
   Lean-checked per file (`S(B)`, `S(B₀)`, `Residual11 B` via the
   reflected checker `test4_false_of`, `Covered j` by decide,
   discharge via `stepon_of_paid_admitted` / `stepon_of_gatefree`).
   `dischargedFin_card`: 47 + 2, all distinct (Lean `decide`).
2. **Landing-identification checks.** Computational (exact integer
   replay in `generate_certs.py`): every paid `B = 3178 + 4608j`
   with `Covered j`; `forwardCheck B B = bank B B =
   paidReaches B B = test4 B = false` for all 49; Class11 residue
   `≠ 12374` for all 49; and the landing caveat value
   `test4 (B / 144) = false` for all 49 — so the StrictResidual11
   pattern (`test4 B`) and the upstream form (`test4 (B/144)`)
   agree on every discharged parent. Still open at landing:
   identification of mirror `S`/`StepOn`/`Q`/`V` with the upstream
   definitions (no upstream import in this packet), and the
   `hq`/`q_of_sparse_below` discharge beyond the admitted instance.
3. **Orbit-join telescope (Lean-checked exact algebra).**
   `OrbitJoinTelescope.lean`: clock offset of an exact join =
   difference of stride valuations; three-ray and list telescopes
   (intermediate stride cancels); cyclic stack totals zero — pure
   orbit joins cannot buy net asynchrony (Profile214 arms);
   minimax path-rank accounting (`pathRank`, appending a
   no-larger anchor is free). A rank-paid comparison is a different
   edge type (Below-licensed at strictly smaller sparse rank), not
   a bound identity. Not proved: the per-join arithmetic input
   (offset = valuation difference for a concrete join).
4. **Anchor minimax (finite test, computational).**
   `anchor_minimax.py` verifies exactly: the example
   `339562 → 3056057` via paid anchors `170938, 11386`, joins
   `407, 17, 71`, leg clocks `[43, 42, 45, 38, 47, 36] ≤ 48`,
   cost = max rank `170938`, not the sum; and the direct-meeting
   census under the stated definition (first 50,000 Profile214
   pairs, shortcut orbits, cap 48/arm) = **2846**. The reported
   counts direct 2989 / ≤1 paid 3415 / recursive 3452 are **not
   reproduced** — a different clock/anchor-license convention
   (unpinned in the dispatch); any-smaller-anchor collapse is not
   the paid license (sparse rank + Below still required) and its
   naive enumeration OOMs. The 37 recursive wins are reported,
   not verified, and are not Residual11 discharges either way.
   Next: pin the census convention, recursion on the pinned
   residual, affine rule for a whole family.

No Collatz claim anywhere: T1 discharges exactly these 49 parents;
`R_newFin` is untouched.

## Code stack (arXiv × MSC) and bridge intersections

Stack: **NT × DS × CO × LO × PR × SP × OC**.
MSC: 11B83 (Collatz-type), 37P20 (arithmetic dynamics), 05C38 /
05C12 (paths, distance in graphs), 03E05 / 03B30 (quantifier
structure, foundations of proof), 68V15 (theorem proving),
60J10 / 60C05 (Markov / probabilistic method — choose the cut to
investigate, do not count crossed rows), 90C35 / 90C27
(minimax / combinatorial optimization), 11A07 (congruences),
37A45 (relations with number theory).

| Pair | Bridge lemma / meta idea it buys here |
|---|---|
| NT×DS | Exact join arithmetic: stride-valuation difference = clock offset; parity words are legal orbit edges only when the congruence closes. |
| DS×CO | Orbit meetings collapse to components; a route is a graph path, its obstruction a separating cut. |
| CO×OC | Minimax path rank: cheapest route = largest anchor rank on it; dual = minimum separating cut (pay max, not sum). |
| LO×NT | `StepOn` quantifier shape: one `Below`-licensed paid edge per parent vs a uniform rule for every survivor — ∃/∀ order is the theorem. |
| LO×CO | Logic licenses paid edges: `Q P B` transports along component edges only where Below pays strictly below parent rank. |
| PR×CO | Probability chooses which cut to investigate (expected rank drop per probe), not a count of crossed rows. |
| SP×DS | Spectral / renewal view of parity-word frequencies (Lemma D density): surviving rays are thin, so anchors are scarce. |
| OC×NT | Optimization over kernels/anchors subject to exact rational certificates (`9ab<8` shape): win = replayable certificate, loss = candidate only. |
| LO×PR | Uniform gap vs per-family penalty: a probabilistic heuristic never upgrades ∀∃ to ∃∀. |
| DS×SP | Transfer-operator gap would price clock asynchrony; telescope says pure joins price it at zero — the gap must come from paid edges. |

Jobs per code: NT arithmetic legal orbit edges; DS dynamics
certify the joins; CO graph path/cut; LO logic licenses paid
edges; PR choose the cut to investigate; SP scarcity/density of
anchors; OC lowest maximum rank (minimax).

## Verification

`verify.sh`: compiles `PaidGlue → PaidMach → Test4Check`, all 49
certificate modules (separate processes, oleans), `T1Assembly`,
`OrbitJoinTelescope`, all `-DwarningAsError=true`, checks no
`sorryAx` in axiom audits and no `sorry`/`admit`/`native_decide`
in the new files, runs `anchor_minimax.py`. Lean 4.35.0-rc2.
`PaidGlue.lean` / `PaidMach.lean` / `Test4Check.lean` are vendored
verbatim from `research/paid14-lemma-d-arm2/` (#86) so the packet
is standalone; provenance noted, no upstream import.

## Next flip

Landing identification against upstream definitions
(`S`, `StepOn`, `test4 (B/144)` form — values already agree on
all 49), then `StepOn S R_newFin` recursion: pinned-residual
anchor recursion + affine rule for a whole family. Lemma D final
assembly and the `2/3 mod 8` arm-2 invariant remain the other
open gates.
