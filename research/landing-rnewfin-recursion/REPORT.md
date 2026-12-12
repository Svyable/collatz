# Landing identification + `R_newFin` recursion

Date: 2026-12-11. Context: T1 49-case merged #87, Lemma D #88,
arm2 #89, anchor minimax finite (#90 draft). No Collatz claim.

## Proved (Lean-checked, mirror setting)

1. **Landing checks that are statable in this repo** (`Landing.lean`,
   imports T1 `PaidMach`):
   - `PaidCerts.T = collatzStep` pointwise, definitional.
   - Ray table: all 18,822 rays have `b % 144 = 10`, `d % 144 = 0`,
     `0 < b` (kernel `decide`). Hence `S c → c % 144 = 10 ∧ 0 < c`,
     so admittedness `S c → 0 < c ∧ c % 9 = 1` — closing PaidGlue
     discrepancy D3 in the mirror.
   - Spec-signature `q_of_sparse_below_mirror` with no threaded
     `hq` hypothesis.
   - `test4 B = false` for `B < 196609`; hence mirror
     `Residual11` (`test4 B`) and upstream-shaped `Residual11`
     (`test4 (B / 144)`, same Class11 clause) coincide in that range.
   - `Profile P k ↔ Q P (10 + 144 * k)`.
2. **`R_newFin` recursion, exact** (`Recursion.lean`, pure logic
   over PaidGlue `StepOn`):
   - `stepOn_peel_iff`: given `StepOn S D`,
     `StepOn S R ↔ StepOn S (R ∧ ¬D)` for any `R, D`.
   - `stepOn_peelList_iff`: list iteration — each future finite
     discharge packet peels off by this theorem alone.
   - Monotonicity and union split.
   - Instance: given T1, `StepOn S Residual11 ↔
     StepOn S (R_newFin Residual11)`.
3. **Assembly** (`Assembly.lean`, imports T1 #87): all 49 discharged
   parents are in `S`, positive, and in mirror `Residual11`;
   mirror `Residual11` decomposes pointwise as
   `DischargedFin ∨ R_newFin` exclusively; instantiated recursion
   `StepOn S Residual11 ↔ StepOn S (R_newFin Residual11)`.

## Computational (exact replay, `landing_checks.py`)

- Mirror `collatzStep` textually identical to
  `Collatz/Engine.lean`'s.
- Vendored `PrincipiaAdjacent` / `PrincipiaGateFree` sections in
  `PaidGlue.lean` identical to the repo files modulo the documented
  mechanical changes (`split_ifs → split`, imports, `#print axioms`).
- Ray statistics as above; all 49 discharged parents:
  `B % 144 = 10`, not Class11, `test4 (B / 144) = false`. With the
  Lean-checked mirror certificates (`test4 B = false`), the two
  `Residual11` shapes agree on the discharged set.

## Killed / not claimed

- No free progress from recursion: the equivalence is exact, so
  `R_newFin` is neither smaller nor larger than the true residual
  obligation. Peeling is bookkeeping until a new discharge packet
  (or a uniform rule) lands; per the container check, the scaffold
  is only dispensed when `StepOn S (R_newFin Residual11)` is proved.
- The two `Residual11` shapes are **not** identified for general
  `B` here (only `B < 196609` in Lean, and on the 49
  computationally).

## Residual (open, unchanged)

- Upstream landing: identification with Principia definitions at
  the pinned commit (`shortcutStep`, `TriplingMersenneSupport.S`,
  upstream `V`/`Below`/`test4`, `collatz_iff_stepOn_residual11`)
  needs the pinned-build audit; no upstream import exists here.
- `StepOn S (R_newFin Residual11)` itself: the next discharge
  packet or uniform anchor/affine rule (anchor minimax finite
  results bound the cap-48 model; see #90).

## Verification

`verify.sh`: builds the T1 packet (its `verify.sh`), then
`Recursion.lean`, `Landing.lean`, `Assembly.lean` with
`-DwarningAsError=true`, checks no `sorryAx` in axiom audits and no
`sorry`/`admit`/`native_decide`, runs `landing_checks.py`.
Lean 4.35.0-rc2.
