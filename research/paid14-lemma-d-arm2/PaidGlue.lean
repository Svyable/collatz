import Init
import Std.Tactic

/-! # StepOn glue — `stepon_of_paid`, `stepon_of_gatefree`, meeting identity, L4

Status: **LEAN-CHECKED (standalone) — see `LEAN-BOTTLENECK.md` for the exact
build record.** This file proves the §1.4 glue lemmas of
`stepon-integration/STEPON-INTEGRATION.md` (Dec 10, 2026) in a standalone,
core-only Lean file (Lean 4.35.0-rc2, `import Init` + `import Std.Tactic` only,
no Mathlib, no repo imports). Zero escapes and zero custom axioms anywhere
(the `verify.sh` escape-scan must return no hits); check with
`lean -DwarningAsError=true StepOnGlue.lean`.

## What this file is, and what it is not

* PROVED HERE (exit 0 + transitive axiom audit, standard axioms only):
  `stepon_of_paid`, `stepon_of_gatefree` (§1.4), the uniform meeting identity
  `meeting_five : collatzStep^[5] (3178 + 4608 * j) = 298 + 432 * j` (§3.4),
  L4 `arms_normalisation` (§3.2), and the pure-logic glue T2/T3
  (`stepOn_residual11_of_discharged_and_new`,
  `stepOn_new_of_stepOn_residual11`, §1.3).
* NOT proved here: T1 `stepon_discharged` (needs the 47 per-case certificates
  + 2 gate-free certificates — a separate 49× workload, out of scope), T4
  `collatz_iff_stepOn_new` (needs the unaudited
  `collatz_iff_stepOn_residual11`, §3.3), L3 and L5 (stated precisely as
  comments at the end of this file; L3/L5 need `drops`/`SourceRule`/
  `RayBounds`/`BlockingSource`, which live in the Principia closure and are
  not available in this standalone file).
* The two glue lemmas are proved MODULO an explicit hypothesis `hq`, the
  upstream lemma `q_of_sparse_below` (proved in Principia source at
  `11eed2df3650`, `OneFamilyStepBridge`, per the spec §0/§2.1 C6). `hq` is an
  explicit argument of `stepon_of_paid`, not an axiom: at landing it is
  discharged by the import. See discrepancy D3 below for why `q_of_sparse_below`
  is threaded as a hypothesis instead of proved from the mirror definitions.

## Provenance of the vendored sections

* `def collatzStep`: verbatim from `Collatz.Engine` (Svyable/collatz),
  `def collatzStep (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2`.
* `namespace Collatz.PrincipiaAdjacent`: verbatim copy of
  `Collatz/PrincipiaAdjacent.lean` from the local Svyable/collatz snapshot at
  `~/workspace/collatz/backward-m10/repo/` (read-only reference; no git ops
  run), EXCEPT: the `import Collatz.Engine` line is dropped (replaced by the
  `collatzStep` def above), every `split_ifs` is replaced by core `split`
  (`split_ifs` comes from Mathlib via `Engine`; the replacement was validated
  step-by-step — see `smoke.lean`), and the trailing `#print axioms` lines
  are dropped (this file has its own audit section). No proof was changed.
* `namespace Collatz.PrincipiaGateFree`: verbatim copy of
  `Collatz/PrincipiaGateFree.lean` from the same snapshot, with the same three
  mechanical changes (`import Collatz.PrincipiaAdjacent` dropped — the
  namespace precedes it in this file; `split_ifs` → `split`; trailing
  `#print axioms` dropped).
* AT LANDING these two vendored sections are to be DELETED and replaced by
  `import Collatz.PrincipiaAdjacent` / `import Collatz.PrincipiaGateFree`.
  They are vendored here only because this standalone file cannot import the
  repo (the repo's lakefile requires Mathlib `v4.35.0-rc2`, which is not
  fetched on this machine, and the upstream OneFamily closure is not
  vendored anywhere locally).

## Standalone-only prelude (DELETE at landing)

Core-only Lean (`import Init` + `import Std.Tactic`) does NOT provide the
`ℕ` notation, `Function.iterate`, the `f^[n]` notation, or
`Function.iterate_succ_apply` — all four come from Mathlib in the repo
context, which is why the vendored files use them freely. This file defines
all four in a prelude below (verbatim `Function.iterate`:
`iterate f 0 = id`, `iterate f (n+1) = iterate f n ∘ f`;
`^[n]` notation at `max` precedence so `f^[n] x` parses as application —
precedence `:100` does NOT parse in application position and was rejected
after probing). Delete the whole prelude at landing.

## Mirror definitions (upstream interface)

`S`, `Residual11` are opaque predicates (section variables): their real
definitions live upstream (`S` is the 18,822-ray table; `Residual11` is
`test4 (B / 144) = false ∧ ¬ Class11 B`) and are NOT re-derived here. The
following are mirror definitions, exact per spec §0, used only through the
stated lemmas:

* `Q P B := P B ↔ P (9 * B - 1)` — verbatim per spec §0.
* `V S c := if S c then c else 1769481 * c` — verbatim per spec §0
  (`9 * 196609 = 1769481`). Uses classical decidability of `S c`
  (standard axiom `Classical.choice` may appear in audits of lemmas that
  unfold `V`; see D6).
* `TriplingAgreementBelowWith V P B := ∀ c, 0 < c → c % 9 = 1 → V c < B → Q P c`
  — the USED FORM of `Below` per spec §0/§3.8. Its exact upstream unfolding
  is unlocated (open item O-8); if the real unfolding differs, the
  `q_of_sparse_below_of_admitted` lemma and the `hq` hypothesis must be
  re-checked against it.
* `StepOn S R` — mirror of `OneFamilyResidual.StepOn`, with `collatzStep` in
  place of upstream `shortcutStep`. PENDING step_alignment (§3.7 / D4):
  the equality `collatzStep = shortcutStep` cannot even be stated here
  (`shortcutStep` is undefined in this file); the integration file must
  prove it by unfolding both definitions before this `StepOn` can be
  identified with the upstream one.

## Discrepancies found while writing the glue (spec §1.4 sketch gaps)

* D1 — §1.4's `exact profile_of_adjacent_and_small hp j hQ0
  (adjacent_of_covered hp j hcov)` cannot typecheck as written: `hQ0` has
  type `P b₀ ↔ P (9 * b₀ - 1)`, but `profile_of_adjacent_and_small` expects
  `small : Profile P (2 + 3 * j)`; and the goal `Q P b` is not
  `Profile P (22 + 32 * j)`. Two `omega` arithmetic conversions are needed
  (now in the proof: `hQ0` → `Profile P (2 + 3 * j)`, and
  `Profile P (22 + 32 * j)` → `Q P b`).
* D2 — §1.4's `exact profile_of_covered hp j hcov` for `stepon_of_gatefree`
  likewise needs the `Profile` → `Q` conversion (now in the proof).
* D3 — `q_of_sparse_below` as stated in the spec (§0: `S B → S c → c < B →
  Below → (P c ↔ P (9 * c - 1))`) is NOT provable from the mirror `Below`
  definition for arbitrary `c`: `Below` only yields `Q P c` for ADMITTED `c`
  (`0 < c`, `c % 9 = 1`), and the mirror file cannot prove `S c → admitted c`
  (`S` is opaque here). Upstream must discharge admittedness from `S`'s
  definition (open item O-8). Hence the file threads `q_of_sparse_below` as
  the explicit hypothesis `hq` of `stepon_of_paid`, AND proves the admitted
  version `q_of_sparse_below_of_admitted` from the mirror definitions, so
  the exact gap is one lemma: `∀ c, S c → 0 < c ∧ c % 9 = 1`.
* D4 — step_alignment (§3.7) cannot be stated here (see above).
* D5 — `hR` in `stepon_of_paid` and `hS`, `hR`, `below` in
  `stepon_of_gatefree` are UNUSED by the `Q`-proofs: they are part of the
  `Discharged`-membership shape, not proof inputs. (In particular the
  gate-free discharge needs no `Below` use at all, as the spec notes.) The
  `unusedVariables` linter is disabled locally for the two theorems with
  `set_option ... in`, so their statements keep the spec's exact binder
  names; the linter stays on everywhere else.
* D6 — `V`'s mirror definition uses `Classical.propDecidable` for `S c`;
  lemmas unfolding `V` may therefore depend on `Classical.choice`
  (standard axiom). The real upstream `V` is `rank Nat.size paperRequests
  196609` and computable; the mirror is adequate for the glue because only
  `V c = c` for `c ∈ S` is ever used (`V_eq_of_mem`).
-/

/-! ## Standalone-only prelude (DELETE at landing — see the header) -/

/-- `ℕ` notation (from Mathlib in the repo context). -/
notation "ℕ" => Nat

/-- Function iteration (from Mathlib in the repo context). -/
def Function.iterate {α : Type} (f : α → α) : Nat → α → α
  | 0 => id
  | n + 1 => Function.iterate f n ∘ f

/-- `f^[n]` notation for `Function.iterate f n` (from Mathlib in the repo
context). `max` precedence is load-bearing: at `:100` the term `f^[n] x`
does not parse as application. -/
notation:max f "^[" n "]" => Function.iterate f n

theorem Function.iterate_succ_apply {α : Type} (f : α → α) (n : Nat) (x : α) :
    f^[n + 1] x = f^[n] (f x) := rfl

/-- The shortcut Collatz map: halve evens, send odd `n` to `(3n+1)/2`.
Verbatim from `Collatz.Engine` (Svyable/collatz). -/
def collatzStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2


/-!
# Adjacent comparison certificates (experimental, pending CI)
Source for the target: PrincipiaMathOrg/collatz-low-clocks PR #8,
commit 11eed2df36508618af4ec2a3df933af752e8d6d2,
OneFamilyNormalForm.lean. The affine words below were independently
generated by splitting on the parity of the parameter.

The result concerns arbitrary shortcut-invariant predicates. It does NOT
assume Collatz and does NOT certify the upstream one-family reduction.
The smaller-parent gate is an explicit hypothesis, not a free comparison
under the sparse weighted rank.
-/
namespace Collatz.PrincipiaAdjacent

private theorem iterStep {n x y z : ℕ}
    (h : collatzStep x = y) (h' : collatzStep^[n] y = z) :
    collatzStep^[n + 1] x = z := by
  rw [Function.iterate_succ_apply, h, h']

private theorem label {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    {n x y : ℕ} (h : collatzStep^[n] x = y) : P x ↔ P y := by
  subst y
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (hp x).trans ih

def Profile (P : ℕ → Prop) (k : ℕ) : Prop :=
  P (10 + 144 * k) ↔ P (89 + 1296 * k)

def Adjacent (P : ℕ → Prop) (j : ℕ) : Prop :=
  P (4525 + 6561 * j) ↔ P (4526 + 6561 * j)

theorem ray_7_3_left (t : ℕ) :
    collatzStep^[3] (50452 + 52488 * t) = 18920 + 19683 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (50452 + 52488 * t) = 25226 + 26244 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (25226 + 26244 * t) = 12613 + 13122 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (12613 + 13122 * t) = 18920 + 19683 * t) (rfl)))

theorem ray_7_3_right (t : ℕ) :
    collatzStep^[3] (50453 + 52488 * t) = 18920 + 19683 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (50453 + 52488 * t) = 75680 + 78732 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (75680 + 78732 * t) = 37840 + 39366 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (37840 + 39366 * t) = 18920 + 19683 * t) (rfl)))

theorem ray_7_3 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Adjacent P (7 + 8 * t) := by
  unfold Adjacent
  rw [show 4525 + 6561 * (7 + 8 * t) = 50452 + 52488 * t by omega,
      show 4526 + 6561 * (7 + 8 * t) = 50453 + 52488 * t by omega]
  exact (label hp (ray_7_3_left t)).trans (label hp (ray_7_3_right t)).symm

theorem ray_5_4_left (t : ℕ) :
    collatzStep^[4] (37330 + 104976 * t) = 20999 + 59049 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (37330 + 104976 * t) = 18665 + 52488 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (18665 + 52488 * t) = 27998 + 78732 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (27998 + 78732 * t) = 13999 + 39366 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (13999 + 39366 * t) = 20999 + 59049 * t) (rfl))))

theorem ray_5_4_right (t : ℕ) :
    collatzStep^[4] (37331 + 104976 * t) = 20999 + 59049 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (37331 + 104976 * t) = 55997 + 157464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (55997 + 157464 * t) = 83996 + 236196 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (83996 + 236196 * t) = 41998 + 118098 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (41998 + 118098 * t) = 20999 + 59049 * t) (rfl))))

theorem ray_5_4 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Adjacent P (5 + 16 * t) := by
  unfold Adjacent
  rw [show 4525 + 6561 * (5 + 16 * t) = 37330 + 104976 * t by omega,
      show 4526 + 6561 * (5 + 16 * t) = 37331 + 104976 * t by omega]
  exact (label hp (ray_5_4_left t)).trans (label hp (ray_5_4_right t)).symm

theorem ray_24_5_left (t : ℕ) :
    collatzStep^[5] (161989 + 209952 * t) = 45560 + 59049 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (161989 + 209952 * t) = 242984 + 314928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (242984 + 314928 * t) = 121492 + 157464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (121492 + 157464 * t) = 60746 + 78732 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (60746 + 78732 * t) = 30373 + 39366 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (30373 + 39366 * t) = 45560 + 59049 * t) (rfl)))))

theorem ray_24_5_right (t : ℕ) :
    collatzStep^[5] (161990 + 209952 * t) = 45560 + 59049 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (161990 + 209952 * t) = 80995 + 104976 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (80995 + 104976 * t) = 121493 + 157464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (121493 + 157464 * t) = 182240 + 236196 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (182240 + 236196 * t) = 91120 + 118098 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (91120 + 118098 * t) = 45560 + 59049 * t) (rfl)))))

theorem ray_24_5 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Adjacent P (24 + 32 * t) := by
  unfold Adjacent
  rw [show 4525 + 6561 * (24 + 32 * t) = 161989 + 209952 * t by omega,
      show 4526 + 6561 * (24 + 32 * t) = 161990 + 209952 * t by omega]
  exact (label hp (ray_24_5_left t)).trans (label hp (ray_24_5_right t)).symm

theorem ray_9_5_left (t : ℕ) :
    collatzStep^[5] (63574 + 209952 * t) = 53642 + 177147 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (63574 + 209952 * t) = 31787 + 104976 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (31787 + 104976 * t) = 47681 + 157464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (47681 + 157464 * t) = 71522 + 236196 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (71522 + 236196 * t) = 35761 + 118098 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (35761 + 118098 * t) = 53642 + 177147 * t) (rfl)))))

theorem ray_9_5_right (t : ℕ) :
    collatzStep^[5] (63575 + 209952 * t) = 53642 + 177147 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (63575 + 209952 * t) = 95363 + 314928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (95363 + 314928 * t) = 143045 + 472392 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (143045 + 472392 * t) = 214568 + 708588 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (214568 + 708588 * t) = 107284 + 354294 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (107284 + 354294 * t) = 53642 + 177147 * t) (rfl)))))

theorem ray_9_5 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Adjacent P (9 + 32 * t) := by
  unfold Adjacent
  rw [show 4525 + 6561 * (9 + 32 * t) = 63574 + 209952 * t by omega,
      show 4526 + 6561 * (9 + 32 * t) = 63575 + 209952 * t by omega]
  exact (label hp (ray_9_5_left t)).trans (label hp (ray_9_5_right t)).symm

theorem ray_0_6_left (t : ℕ) :
    collatzStep^[6] (4525 + 419904 * t) = 1910 + 177147 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (4525 + 419904 * t) = 6788 + 629856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (6788 + 629856 * t) = 3394 + 314928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (3394 + 314928 * t) = 1697 + 157464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1697 + 157464 * t) = 2546 + 236196 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (2546 + 236196 * t) = 1273 + 118098 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1273 + 118098 * t) = 1910 + 177147 * t) (rfl))))))

theorem ray_0_6_right (t : ℕ) :
    collatzStep^[6] (4526 + 419904 * t) = 1910 + 177147 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (4526 + 419904 * t) = 2263 + 209952 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (2263 + 209952 * t) = 3395 + 314928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (3395 + 314928 * t) = 5093 + 472392 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (5093 + 472392 * t) = 7640 + 708588 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (7640 + 708588 * t) = 3820 + 354294 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (3820 + 354294 * t) = 1910 + 177147 * t) (rfl))))))

theorem ray_0_6 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Adjacent P (0 + 64 * t) := by
  unfold Adjacent
  rw [show 4525 + 6561 * (0 + 64 * t) = 4525 + 419904 * t by omega,
      show 4526 + 6561 * (0 + 64 * t) = 4526 + 419904 * t by omega]
  exact (label hp (ray_0_6_left t)).trans (label hp (ray_0_6_right t)).symm

theorem ray_1_6_left (t : ℕ) :
    collatzStep^[6] (11086 + 419904 * t) = 14033 + 531441 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (11086 + 419904 * t) = 5543 + 209952 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (5543 + 209952 * t) = 8315 + 314928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (8315 + 314928 * t) = 12473 + 472392 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (12473 + 472392 * t) = 18710 + 708588 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (18710 + 708588 * t) = 9355 + 354294 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (9355 + 354294 * t) = 14033 + 531441 * t) (rfl))))))

theorem ray_1_6_right (t : ℕ) :
    collatzStep^[6] (11087 + 419904 * t) = 14033 + 531441 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (11087 + 419904 * t) = 16631 + 629856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (16631 + 629856 * t) = 24947 + 944784 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (24947 + 944784 * t) = 37421 + 1417176 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (37421 + 1417176 * t) = 56132 + 2125764 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (56132 + 2125764 * t) = 28066 + 1062882 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (28066 + 1062882 * t) = 14033 + 531441 * t) (rfl))))))

theorem ray_1_6 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Adjacent P (1 + 64 * t) := by
  unfold Adjacent
  rw [show 4525 + 6561 * (1 + 64 * t) = 11086 + 419904 * t by omega,
      show 4526 + 6561 * (1 + 64 * t) = 11087 + 419904 * t by omega]
  exact (label hp (ray_1_6_left t)).trans (label hp (ray_1_6_right t)).symm

theorem ray_112_7_left (t : ℕ) :
    collatzStep^[7] (739357 + 839808 * t) = 467876 + 531441 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (739357 + 839808 * t) = 1109036 + 1259712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1109036 + 1259712 * t) = 554518 + 629856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (554518 + 629856 * t) = 277259 + 314928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (277259 + 314928 * t) = 415889 + 472392 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (415889 + 472392 * t) = 623834 + 708588 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (623834 + 708588 * t) = 311917 + 354294 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (311917 + 354294 * t) = 467876 + 531441 * t) (rfl)))))))

theorem ray_112_7_right (t : ℕ) :
    collatzStep^[7] (739358 + 839808 * t) = 467876 + 531441 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (739358 + 839808 * t) = 369679 + 419904 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (369679 + 419904 * t) = 554519 + 629856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (554519 + 629856 * t) = 831779 + 944784 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (831779 + 944784 * t) = 1247669 + 1417176 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1247669 + 1417176 * t) = 1871504 + 2125764 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1871504 + 2125764 * t) = 935752 + 1062882 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (935752 + 1062882 * t) = 467876 + 531441 * t) (rfl)))))))

theorem ray_112_7 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Adjacent P (112 + 128 * t) := by
  unfold Adjacent
  rw [show 4525 + 6561 * (112 + 128 * t) = 739357 + 839808 * t by omega,
      show 4526 + 6561 * (112 + 128 * t) = 739358 + 839808 * t by omega]
  exact (label hp (ray_112_7_left t)).trans (label hp (ray_112_7_right t)).symm

theorem ray_4_7_left (t : ℕ) :
    collatzStep^[7] (30769 + 839808 * t) = 6491 + 177147 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (30769 + 839808 * t) = 46154 + 1259712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (46154 + 1259712 * t) = 23077 + 629856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (23077 + 629856 * t) = 34616 + 944784 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (34616 + 944784 * t) = 17308 + 472392 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (17308 + 472392 * t) = 8654 + 236196 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (8654 + 236196 * t) = 4327 + 118098 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (4327 + 118098 * t) = 6491 + 177147 * t) (rfl)))))))

theorem ray_4_7_right (t : ℕ) :
    collatzStep^[7] (30770 + 839808 * t) = 6491 + 177147 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (30770 + 839808 * t) = 15385 + 419904 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (15385 + 419904 * t) = 23078 + 629856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (23078 + 629856 * t) = 11539 + 314928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (11539 + 314928 * t) = 17309 + 472392 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (17309 + 472392 * t) = 25964 + 708588 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (25964 + 708588 * t) = 12982 + 354294 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (12982 + 354294 * t) = 6491 + 177147 * t) (rfl)))))))

theorem ray_4_7 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Adjacent P (4 + 128 * t) := by
  unfold Adjacent
  rw [show 4525 + 6561 * (4 + 128 * t) = 30769 + 839808 * t by omega,
      show 4526 + 6561 * (4 + 128 * t) = 30770 + 839808 * t by omega]
  exact (label hp (ray_4_7_left t)).trans (label hp (ray_4_7_right t)).symm

theorem ray_17_7_left (t : ℕ) :
    collatzStep^[7] (116062 + 839808 * t) = 220340 + 1594323 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (116062 + 839808 * t) = 58031 + 419904 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (58031 + 419904 * t) = 87047 + 629856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (87047 + 629856 * t) = 130571 + 944784 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (130571 + 944784 * t) = 195857 + 1417176 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (195857 + 1417176 * t) = 293786 + 2125764 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (293786 + 2125764 * t) = 146893 + 1062882 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (146893 + 1062882 * t) = 220340 + 1594323 * t) (rfl)))))))

theorem ray_17_7_right (t : ℕ) :
    collatzStep^[7] (116063 + 839808 * t) = 220340 + 1594323 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (116063 + 839808 * t) = 174095 + 1259712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (174095 + 1259712 * t) = 261143 + 1889568 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (261143 + 1889568 * t) = 391715 + 2834352 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (391715 + 2834352 * t) = 587573 + 4251528 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (587573 + 4251528 * t) = 881360 + 6377292 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (881360 + 6377292 * t) = 440680 + 3188646 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (440680 + 3188646 * t) = 220340 + 1594323 * t) (rfl)))))))

theorem ray_17_7 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Adjacent P (17 + 128 * t) := by
  unfold Adjacent
  rw [show 4525 + 6561 * (17 + 128 * t) = 116062 + 839808 * t by omega,
      show 4526 + 6561 * (17 + 128 * t) = 116063 + 839808 * t by omega]
  exact (label hp (ray_17_7_left t)).trans (label hp (ray_17_7_right t)).symm

theorem ray_16_8_left (t : ℕ) :
    collatzStep^[8] (109501 + 1679616 * t) = 103943 + 1594323 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (109501 + 1679616 * t) = 164252 + 2519424 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (164252 + 2519424 * t) = 82126 + 1259712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (82126 + 1259712 * t) = 41063 + 629856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (41063 + 629856 * t) = 61595 + 944784 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (61595 + 944784 * t) = 92393 + 1417176 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (92393 + 1417176 * t) = 138590 + 2125764 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (138590 + 2125764 * t) = 69295 + 1062882 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (69295 + 1062882 * t) = 103943 + 1594323 * t) (rfl))))))))

theorem ray_16_8_right (t : ℕ) :
    collatzStep^[8] (109502 + 1679616 * t) = 103943 + 1594323 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (109502 + 1679616 * t) = 54751 + 839808 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (54751 + 839808 * t) = 82127 + 1259712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (82127 + 1259712 * t) = 123191 + 1889568 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (123191 + 1889568 * t) = 184787 + 2834352 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (184787 + 2834352 * t) = 277181 + 4251528 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (277181 + 4251528 * t) = 415772 + 6377292 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (415772 + 6377292 * t) = 207886 + 3188646 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (207886 + 3188646 * t) = 103943 + 1594323 * t) (rfl))))))))

theorem ray_16_8 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Adjacent P (16 + 256 * t) := by
  unfold Adjacent
  rw [show 4525 + 6561 * (16 + 256 * t) = 109501 + 1679616 * t by omega,
      show 4526 + 6561 * (16 + 256 * t) = 109502 + 1679616 * t by omega]
  exact (label hp (ray_16_8_left t)).trans (label hp (ray_16_8_right t)).symm

theorem ray_100_8_left (t : ℕ) :
    collatzStep^[8] (660625 + 1679616 * t) = 209027 + 531441 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (660625 + 1679616 * t) = 990938 + 2519424 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (990938 + 2519424 * t) = 495469 + 1259712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (495469 + 1259712 * t) = 743204 + 1889568 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (743204 + 1889568 * t) = 371602 + 944784 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (371602 + 944784 * t) = 185801 + 472392 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (185801 + 472392 * t) = 278702 + 708588 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (278702 + 708588 * t) = 139351 + 354294 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (139351 + 354294 * t) = 209027 + 531441 * t) (rfl))))))))

theorem ray_100_8_right (t : ℕ) :
    collatzStep^[8] (660626 + 1679616 * t) = 209027 + 531441 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (660626 + 1679616 * t) = 330313 + 839808 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (330313 + 839808 * t) = 495470 + 1259712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (495470 + 1259712 * t) = 247735 + 629856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (247735 + 629856 * t) = 371603 + 944784 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (371603 + 944784 * t) = 557405 + 1417176 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (557405 + 1417176 * t) = 836108 + 2125764 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (836108 + 2125764 * t) = 418054 + 1062882 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (418054 + 1062882 * t) = 209027 + 531441 * t) (rfl))))))))

theorem ray_100_8 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Adjacent P (100 + 256 * t) := by
  unfold Adjacent
  rw [show 4525 + 6561 * (100 + 256 * t) = 660625 + 1679616 * t by omega,
      show 4526 + 6561 * (100 + 256 * t) = 660626 + 1679616 * t by omega]
  exact (label hp (ray_100_8_left t)).trans (label hp (ray_100_8_right t)).symm

theorem ray_246_8_left (t : ℕ) :
    collatzStep^[8] (1618531 + 1679616 * t) = 170705 + 177147 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1618531 + 1679616 * t) = 2427797 + 2519424 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (2427797 + 2519424 * t) = 3641696 + 3779136 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (3641696 + 3779136 * t) = 1820848 + 1889568 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1820848 + 1889568 * t) = 910424 + 944784 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (910424 + 944784 * t) = 455212 + 472392 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (455212 + 472392 * t) = 227606 + 236196 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (227606 + 236196 * t) = 113803 + 118098 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (113803 + 118098 * t) = 170705 + 177147 * t) (rfl))))))))

theorem ray_246_8_right (t : ℕ) :
    collatzStep^[8] (1618532 + 1679616 * t) = 170705 + 177147 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1618532 + 1679616 * t) = 809266 + 839808 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (809266 + 839808 * t) = 404633 + 419904 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (404633 + 419904 * t) = 606950 + 629856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (606950 + 629856 * t) = 303475 + 314928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (303475 + 314928 * t) = 455213 + 472392 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (455213 + 472392 * t) = 682820 + 708588 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (682820 + 708588 * t) = 341410 + 354294 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (341410 + 354294 * t) = 170705 + 177147 * t) (rfl))))))))

theorem ray_246_8 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Adjacent P (246 + 256 * t) := by
  unfold Adjacent
  rw [show 4525 + 6561 * (246 + 256 * t) = 1618531 + 1679616 * t by omega,
      show 4526 + 6561 * (246 + 256 * t) = 1618532 + 1679616 * t by omega]
  exact (label hp (ray_246_8_left t)).trans (label hp (ray_246_8_right t)).symm

theorem ray_241_8_left (t : ℕ) :
    collatzStep^[8] (1585726 + 1679616 * t) = 4515608 + 4782969 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1585726 + 1679616 * t) = 792863 + 839808 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (792863 + 839808 * t) = 1189295 + 1259712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1189295 + 1259712 * t) = 1783943 + 1889568 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1783943 + 1889568 * t) = 2675915 + 2834352 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (2675915 + 2834352 * t) = 4013873 + 4251528 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (4013873 + 4251528 * t) = 6020810 + 6377292 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (6020810 + 6377292 * t) = 3010405 + 3188646 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (3010405 + 3188646 * t) = 4515608 + 4782969 * t) (rfl))))))))

theorem ray_241_8_right (t : ℕ) :
    collatzStep^[8] (1585727 + 1679616 * t) = 4515608 + 4782969 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1585727 + 1679616 * t) = 2378591 + 2519424 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (2378591 + 2519424 * t) = 3567887 + 3779136 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (3567887 + 3779136 * t) = 5351831 + 5668704 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (5351831 + 5668704 * t) = 8027747 + 8503056 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (8027747 + 8503056 * t) = 12041621 + 12754584 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (12041621 + 12754584 * t) = 18062432 + 19131876 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (18062432 + 19131876 * t) = 9031216 + 9565938 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (9031216 + 9565938 * t) = 4515608 + 4782969 * t) (rfl))))))))

theorem ray_241_8 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Adjacent P (241 + 256 * t) := by
  unfold Adjacent
  rw [show 4525 + 6561 * (241 + 256 * t) = 1585726 + 1679616 * t by omega,
      show 4526 + 6561 * (241 + 256 * t) = 1585727 + 1679616 * t by omega]
  exact (label hp (ray_241_8_left t)).trans (label hp (ray_241_8_right t)).symm

/-- Disjoint dyadic rays, covering 82 of 256 residues mod 256. -/
def Covered (j : ℕ) : Prop :=
  j % 8 = 7 ∨
  j % 16 = 5 ∨
  j % 32 = 24 ∨
  j % 32 = 9 ∨
  j % 64 = 0 ∨
  j % 64 = 1 ∨
  j % 128 = 112 ∨
  j % 128 = 4 ∨
  j % 128 = 17 ∨
  j % 256 = 16 ∨
  j % 256 = 100 ∨
  j % 256 = 246 ∨
  j % 256 = 241

theorem adjacent_of_covered {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (j : ℕ) (h : Covered j) :
    Adjacent P j := by
  unfold Covered at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12
  · rw [show j = 7 + 8 * (j / 8) by omega]
    exact ray_7_3 hp (j / 8)
  · rw [show j = 5 + 16 * (j / 16) by omega]
    exact ray_5_4 hp (j / 16)
  · rw [show j = 24 + 32 * (j / 32) by omega]
    exact ray_24_5 hp (j / 32)
  · rw [show j = 9 + 32 * (j / 32) by omega]
    exact ray_9_5 hp (j / 32)
  · rw [show j = 0 + 64 * (j / 64) by omega]
    exact ray_0_6 hp (j / 64)
  · rw [show j = 1 + 64 * (j / 64) by omega]
    exact ray_1_6 hp (j / 64)
  · rw [show j = 112 + 128 * (j / 128) by omega]
    exact ray_112_7 hp (j / 128)
  · rw [show j = 4 + 128 * (j / 128) by omega]
    exact ray_4_7 hp (j / 128)
  · rw [show j = 17 + 128 * (j / 128) by omega]
    exact ray_17_7 hp (j / 128)
  · rw [show j = 16 + 256 * (j / 256) by omega]
    exact ray_16_8 hp (j / 256)
  · rw [show j = 100 + 256 * (j / 256) by omega]
    exact ray_100_8 hp (j / 256)
  · rw [show j = 246 + 256 * (j / 256) by omega]
    exact ray_246_8 hp (j / 256)
  · rw [show j = 241 + 256 * (j / 256) by omega]
    exact ray_241_8 hp (j / 256)

theorem large_left (j : ℕ) :
    collatzStep^[6] (3178 + 4608 * j) = 149 + 216 * j :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (3178 + 4608 * j) = 1589 + 2304 * j)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1589 + 2304 * j) = 2384 + 3456 * j)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (2384 + 3456 * j) = 1192 + 1728 * j)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1192 + 1728 * j) = 596 + 864 * j)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (596 + 864 * j) = 298 + 432 * j)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (298 + 432 * j) = 149 + 216 * j) (rfl))))))

theorem large_right (j : ℕ) :
    collatzStep^[9] (28601 + 41472 * j) = 4525 + 6561 * j :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (28601 + 41472 * j) = 42902 + 62208 * j)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (42902 + 62208 * j) = 21451 + 31104 * j)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (21451 + 31104 * j) = 32177 + 46656 * j)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (32177 + 46656 * j) = 48266 + 69984 * j)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (48266 + 69984 * j) = 24133 + 34992 * j)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (24133 + 34992 * j) = 36200 + 52488 * j)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (36200 + 52488 * j) = 18100 + 26244 * j)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (18100 + 26244 * j) = 9050 + 13122 * j)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (9050 + 13122 * j) = 4525 + 6561 * j) (rfl)))))))))

theorem small_left (j : ℕ) :
    collatzStep^[1] (298 + 432 * j) = 149 + 216 * j :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (298 + 432 * j) = 149 + 216 * j) (rfl)

theorem small_right (j : ℕ) :
    collatzStep^[4] (2681 + 3888 * j) = 4526 + 6561 * j :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (2681 + 3888 * j) = 4022 + 5832 * j)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (4022 + 5832 * j) = 2011 + 2916 * j)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (2011 + 2916 * j) = 3017 + 4374 * j)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (3017 + 4374 * j) = 4526 + 6561 * j) (rfl))))

/-- The two profile comparisons share a left label. Thus the smaller
comparison plus the adjacent comparison closes the larger one. -/
theorem profile_of_adjacent_and_small {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (j : ℕ)
    (small : Profile P (2 + 3 * j)) (adj : Adjacent P j) :
    Profile P (22 + 32 * j) := by
  unfold Profile at small ⊢
  unfold Adjacent at adj
  rw [show 10 + 144 * (2 + 3 * j) = 298 + 432 * j by omega,
      show 89 + 1296 * (2 + 3 * j) = 2681 + 3888 * j by omega] at small
  rw [show 10 + 144 * (22 + 32 * j) = 3178 + 4608 * j by omega,
      show 89 + 1296 * (22 + 32 * j) = 28601 + 41472 * j by omega]
  exact (label hp (large_left j)).trans
    ((label hp (small_left j)).symm.trans
      (small.trans ((label hp (small_right j)).trans
        (adj.symm.trans (label hp (large_right j)).symm))))

theorem profile_of_covered_and_small {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (j : ℕ)
    (small : Profile P (2 + 3 * j)) (h : Covered j) :
    Profile P (22 + 32 * j) :=
  profile_of_adjacent_and_small hp j small (adjacent_of_covered hp j h)

/-- Ordinary descent holds, but the non-sparse rank multiplier does not
fit the large parent's wallet. Sparse membership of the gate must be
established separately to use the upstream sparse induction. -/
theorem small_parent_rank_gap (j : ℕ) :
    298 + 432 * j < 3178 + 4608 * j ∧
    3178 + 4608 * j < 1769481 * (298 + 432 * j) := by omega

end Collatz.PrincipiaAdjacent

/-! Direct affine coalescence for the original profile endpoints on
k = 22+32j. Unlike adjacent transport, these certificates require no
smaller-parent comparison and hence no sparse membership transfer.
Candidate proofs, pending CI. No claim of strict Residual11 shrink. -/

namespace Collatz.PrincipiaGateFree
open Collatz.PrincipiaAdjacent

private theorem iterStep {n x y z : ℕ}
    (h : collatzStep x = y) (h' : collatzStep^[n] y = z) :
    collatzStep^[n + 1] x = z := by
  rw [Function.iterate_succ_apply, h, h']

private theorem label {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    {n x y : ℕ} (h : collatzStep^[n] x = y) : P x ↔ P y := by
  subst y
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (hp x).trans ih

theorem ray_1203_2048_left (t : ℕ) :
    collatzStep^[20] (5546602 + 9437184 * t) = 34706 + 59049 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (5546602 + 9437184 * t) = 2773301 + 4718592 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (2773301 + 4718592 * t) = 4159952 + 7077888 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (4159952 + 7077888 * t) = 2079976 + 3538944 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (2079976 + 3538944 * t) = 1039988 + 1769472 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1039988 + 1769472 * t) = 519994 + 884736 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (519994 + 884736 * t) = 259997 + 442368 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (259997 + 442368 * t) = 389996 + 663552 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (389996 + 663552 * t) = 194998 + 331776 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (194998 + 331776 * t) = 97499 + 165888 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (97499 + 165888 * t) = 146249 + 248832 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (146249 + 248832 * t) = 219374 + 373248 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (219374 + 373248 * t) = 109687 + 186624 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (109687 + 186624 * t) = 164531 + 279936 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (164531 + 279936 * t) = 246797 + 419904 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (246797 + 419904 * t) = 370196 + 629856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (370196 + 629856 * t) = 185098 + 314928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (185098 + 314928 * t) = 92549 + 157464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (92549 + 157464 * t) = 138824 + 236196 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (138824 + 236196 * t) = 69412 + 118098 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (69412 + 118098 * t) = 34706 + 59049 * t) (rfl))))))))))))))))))))

theorem ray_1203_2048_right (t : ℕ) :
    collatzStep^[20] (49919417 + 84934656 * t) = 34706 + 59049 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (49919417 + 84934656 * t) = 74879126 + 127401984 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (74879126 + 127401984 * t) = 37439563 + 63700992 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (37439563 + 63700992 * t) = 56159345 + 95551488 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (56159345 + 95551488 * t) = 84239018 + 143327232 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (84239018 + 143327232 * t) = 42119509 + 71663616 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (42119509 + 71663616 * t) = 63179264 + 107495424 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (63179264 + 107495424 * t) = 31589632 + 53747712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (31589632 + 53747712 * t) = 15794816 + 26873856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (15794816 + 26873856 * t) = 7897408 + 13436928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (7897408 + 13436928 * t) = 3948704 + 6718464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (3948704 + 6718464 * t) = 1974352 + 3359232 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1974352 + 3359232 * t) = 987176 + 1679616 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (987176 + 1679616 * t) = 493588 + 839808 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (493588 + 839808 * t) = 246794 + 419904 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (246794 + 419904 * t) = 123397 + 209952 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (123397 + 209952 * t) = 185096 + 314928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (185096 + 314928 * t) = 92548 + 157464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (92548 + 157464 * t) = 46274 + 78732 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (46274 + 78732 * t) = 23137 + 39366 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (23137 + 39366 * t) = 34706 + 59049 * t) (rfl))))))))))))))))))))

theorem ray_1203_2048 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Profile P (22 + 32 * (1203 + 2048 * t)) := by
  unfold Profile
  rw [show 10 + 144 * (22 + 32 * (1203 + 2048 * t)) = 5546602 + 9437184 * t by omega,
      show 89 + 1296 * (22 + 32 * (1203 + 2048 * t)) = 49919417 + 84934656 * t by omega]
  exact (label hp (ray_1203_2048_left t)).trans (label hp (ray_1203_2048_right t)).symm

theorem ray_1095_2048_left (t : ℕ) :
    collatzStep^[20] (5048938 + 9437184 * t) = 31592 + 59049 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (5048938 + 9437184 * t) = 2524469 + 4718592 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (2524469 + 4718592 * t) = 3786704 + 7077888 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (3786704 + 7077888 * t) = 1893352 + 3538944 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1893352 + 3538944 * t) = 946676 + 1769472 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (946676 + 1769472 * t) = 473338 + 884736 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (473338 + 884736 * t) = 236669 + 442368 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (236669 + 442368 * t) = 355004 + 663552 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (355004 + 663552 * t) = 177502 + 331776 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (177502 + 331776 * t) = 88751 + 165888 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (88751 + 165888 * t) = 133127 + 248832 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (133127 + 248832 * t) = 199691 + 373248 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (199691 + 373248 * t) = 299537 + 559872 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (299537 + 559872 * t) = 449306 + 839808 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (449306 + 839808 * t) = 224653 + 419904 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (224653 + 419904 * t) = 336980 + 629856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (336980 + 629856 * t) = 168490 + 314928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (168490 + 314928 * t) = 84245 + 157464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (84245 + 157464 * t) = 126368 + 236196 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (126368 + 236196 * t) = 63184 + 118098 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (63184 + 118098 * t) = 31592 + 59049 * t) (rfl))))))))))))))))))))

theorem ray_1095_2048_right (t : ℕ) :
    collatzStep^[20] (45440441 + 84934656 * t) = 31592 + 59049 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (45440441 + 84934656 * t) = 68160662 + 127401984 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (68160662 + 127401984 * t) = 34080331 + 63700992 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (34080331 + 63700992 * t) = 51120497 + 95551488 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (51120497 + 95551488 * t) = 76680746 + 143327232 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (76680746 + 143327232 * t) = 38340373 + 71663616 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (38340373 + 71663616 * t) = 57510560 + 107495424 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (57510560 + 107495424 * t) = 28755280 + 53747712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (28755280 + 53747712 * t) = 14377640 + 26873856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (14377640 + 26873856 * t) = 7188820 + 13436928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (7188820 + 13436928 * t) = 3594410 + 6718464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (3594410 + 6718464 * t) = 1797205 + 3359232 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1797205 + 3359232 * t) = 2695808 + 5038848 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (2695808 + 5038848 * t) = 1347904 + 2519424 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1347904 + 2519424 * t) = 673952 + 1259712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (673952 + 1259712 * t) = 336976 + 629856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (336976 + 629856 * t) = 168488 + 314928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (168488 + 314928 * t) = 84244 + 157464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (84244 + 157464 * t) = 42122 + 78732 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (42122 + 78732 * t) = 21061 + 39366 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (21061 + 39366 * t) = 31592 + 59049 * t) (rfl))))))))))))))))))))

theorem ray_1095_2048 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Profile P (22 + 32 * (1095 + 2048 * t)) := by
  unfold Profile
  rw [show 10 + 144 * (22 + 32 * (1095 + 2048 * t)) = 5048938 + 9437184 * t by omega,
      show 89 + 1296 * (22 + 32 * (1095 + 2048 * t)) = 45440441 + 84934656 * t by omega]
  exact (label hp (ray_1095_2048_left t)).trans (label hp (ray_1095_2048_right t)).symm

theorem ray_2579_4096_left (t : ℕ) :
    collatzStep^[21] (11887210 + 18874368 * t) = 37190 + 59049 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (11887210 + 18874368 * t) = 5943605 + 9437184 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (5943605 + 9437184 * t) = 8915408 + 14155776 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (8915408 + 14155776 * t) = 4457704 + 7077888 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (4457704 + 7077888 * t) = 2228852 + 3538944 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (2228852 + 3538944 * t) = 1114426 + 1769472 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1114426 + 1769472 * t) = 557213 + 884736 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (557213 + 884736 * t) = 835820 + 1327104 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (835820 + 1327104 * t) = 417910 + 663552 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (417910 + 663552 * t) = 208955 + 331776 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (208955 + 331776 * t) = 313433 + 497664 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (313433 + 497664 * t) = 470150 + 746496 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (470150 + 746496 * t) = 235075 + 373248 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (235075 + 373248 * t) = 352613 + 559872 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (352613 + 559872 * t) = 528920 + 839808 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (528920 + 839808 * t) = 264460 + 419904 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (264460 + 419904 * t) = 132230 + 209952 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (132230 + 209952 * t) = 66115 + 104976 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (66115 + 104976 * t) = 99173 + 157464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (99173 + 157464 * t) = 148760 + 236196 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (148760 + 236196 * t) = 74380 + 118098 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (74380 + 118098 * t) = 37190 + 59049 * t) (rfl)))))))))))))))))))))

theorem ray_2579_4096_right (t : ℕ) :
    collatzStep^[21] (106984889 + 169869312 * t) = 37190 + 59049 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (106984889 + 169869312 * t) = 160477334 + 254803968 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (160477334 + 254803968 * t) = 80238667 + 127401984 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (80238667 + 127401984 * t) = 120358001 + 191102976 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (120358001 + 191102976 * t) = 180537002 + 286654464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (180537002 + 286654464 * t) = 90268501 + 143327232 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (90268501 + 143327232 * t) = 135402752 + 214990848 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (135402752 + 214990848 * t) = 67701376 + 107495424 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (67701376 + 107495424 * t) = 33850688 + 53747712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (33850688 + 53747712 * t) = 16925344 + 26873856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (16925344 + 26873856 * t) = 8462672 + 13436928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (8462672 + 13436928 * t) = 4231336 + 6718464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (4231336 + 6718464 * t) = 2115668 + 3359232 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (2115668 + 3359232 * t) = 1057834 + 1679616 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1057834 + 1679616 * t) = 528917 + 839808 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (528917 + 839808 * t) = 793376 + 1259712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (793376 + 1259712 * t) = 396688 + 629856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (396688 + 629856 * t) = 198344 + 314928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (198344 + 314928 * t) = 99172 + 157464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (99172 + 157464 * t) = 49586 + 78732 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (49586 + 78732 * t) = 24793 + 39366 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (24793 + 39366 * t) = 37190 + 59049 * t) (rfl)))))))))))))))))))))

theorem ray_2579_4096 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Profile P (22 + 32 * (2579 + 4096 * t)) := by
  unfold Profile
  rw [show 10 + 144 * (22 + 32 * (2579 + 4096 * t)) = 11887210 + 18874368 * t by omega,
      show 89 + 1296 * (22 + 32 * (2579 + 4096 * t)) = 106984889 + 169869312 * t by omega]
  exact (label hp (ray_2579_4096_left t)).trans (label hp (ray_2579_4096_right t)).symm

theorem ray_3763_4096_left (t : ℕ) :
    collatzStep^[21] (17343082 + 18874368 * t) = 162776 + 177147 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (17343082 + 18874368 * t) = 8671541 + 9437184 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (8671541 + 9437184 * t) = 13007312 + 14155776 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (13007312 + 14155776 * t) = 6503656 + 7077888 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (6503656 + 7077888 * t) = 3251828 + 3538944 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (3251828 + 3538944 * t) = 1625914 + 1769472 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1625914 + 1769472 * t) = 812957 + 884736 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (812957 + 884736 * t) = 1219436 + 1327104 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1219436 + 1327104 * t) = 609718 + 663552 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (609718 + 663552 * t) = 304859 + 331776 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (304859 + 331776 * t) = 457289 + 497664 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (457289 + 497664 * t) = 685934 + 746496 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (685934 + 746496 * t) = 342967 + 373248 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (342967 + 373248 * t) = 514451 + 559872 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (514451 + 559872 * t) = 771677 + 839808 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (771677 + 839808 * t) = 1157516 + 1259712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1157516 + 1259712 * t) = 578758 + 629856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (578758 + 629856 * t) = 289379 + 314928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (289379 + 314928 * t) = 434069 + 472392 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (434069 + 472392 * t) = 651104 + 708588 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (651104 + 708588 * t) = 325552 + 354294 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (325552 + 354294 * t) = 162776 + 177147 * t) (rfl)))))))))))))))))))))

theorem ray_3763_4096_right (t : ℕ) :
    collatzStep^[21] (156087737 + 169869312 * t) = 162776 + 177147 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (156087737 + 169869312 * t) = 234131606 + 254803968 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (234131606 + 254803968 * t) = 117065803 + 127401984 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (117065803 + 127401984 * t) = 175598705 + 191102976 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (175598705 + 191102976 * t) = 263398058 + 286654464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (263398058 + 286654464 * t) = 131699029 + 143327232 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (131699029 + 143327232 * t) = 197548544 + 214990848 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (197548544 + 214990848 * t) = 98774272 + 107495424 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (98774272 + 107495424 * t) = 49387136 + 53747712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (49387136 + 53747712 * t) = 24693568 + 26873856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (24693568 + 26873856 * t) = 12346784 + 13436928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (12346784 + 13436928 * t) = 6173392 + 6718464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (6173392 + 6718464 * t) = 3086696 + 3359232 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (3086696 + 3359232 * t) = 1543348 + 1679616 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1543348 + 1679616 * t) = 771674 + 839808 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (771674 + 839808 * t) = 385837 + 419904 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (385837 + 419904 * t) = 578756 + 629856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (578756 + 629856 * t) = 289378 + 314928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (289378 + 314928 * t) = 144689 + 157464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (144689 + 157464 * t) = 217034 + 236196 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (217034 + 236196 * t) = 108517 + 118098 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (108517 + 118098 * t) = 162776 + 177147 * t) (rfl)))))))))))))))))))))

theorem ray_3763_4096 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Profile P (22 + 32 * (3763 + 4096 * t)) := by
  unfold Profile
  rw [show 10 + 144 * (22 + 32 * (3763 + 4096 * t)) = 17343082 + 18874368 * t by omega,
      show 89 + 1296 * (22 + 32 * (3763 + 4096 * t)) = 156087737 + 169869312 * t by omega]
  exact (label hp (ray_3763_4096_left t)).trans (label hp (ray_3763_4096_right t)).symm

theorem ray_3655_4096_left (t : ℕ) :
    collatzStep^[21] (16845418 + 18874368 * t) = 158105 + 177147 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (16845418 + 18874368 * t) = 8422709 + 9437184 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (8422709 + 9437184 * t) = 12634064 + 14155776 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (12634064 + 14155776 * t) = 6317032 + 7077888 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (6317032 + 7077888 * t) = 3158516 + 3538944 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (3158516 + 3538944 * t) = 1579258 + 1769472 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1579258 + 1769472 * t) = 789629 + 884736 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (789629 + 884736 * t) = 1184444 + 1327104 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1184444 + 1327104 * t) = 592222 + 663552 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (592222 + 663552 * t) = 296111 + 331776 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (296111 + 331776 * t) = 444167 + 497664 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (444167 + 497664 * t) = 666251 + 746496 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (666251 + 746496 * t) = 999377 + 1119744 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (999377 + 1119744 * t) = 1499066 + 1679616 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1499066 + 1679616 * t) = 749533 + 839808 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (749533 + 839808 * t) = 1124300 + 1259712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1124300 + 1259712 * t) = 562150 + 629856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (562150 + 629856 * t) = 281075 + 314928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (281075 + 314928 * t) = 421613 + 472392 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (421613 + 472392 * t) = 632420 + 708588 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (632420 + 708588 * t) = 316210 + 354294 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (316210 + 354294 * t) = 158105 + 177147 * t) (rfl)))))))))))))))))))))

theorem ray_3655_4096_right (t : ℕ) :
    collatzStep^[21] (151608761 + 169869312 * t) = 158105 + 177147 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (151608761 + 169869312 * t) = 227413142 + 254803968 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (227413142 + 254803968 * t) = 113706571 + 127401984 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (113706571 + 127401984 * t) = 170559857 + 191102976 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (170559857 + 191102976 * t) = 255839786 + 286654464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (255839786 + 286654464 * t) = 127919893 + 143327232 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (127919893 + 143327232 * t) = 191879840 + 214990848 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (191879840 + 214990848 * t) = 95939920 + 107495424 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (95939920 + 107495424 * t) = 47969960 + 53747712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (47969960 + 53747712 * t) = 23984980 + 26873856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (23984980 + 26873856 * t) = 11992490 + 13436928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (11992490 + 13436928 * t) = 5996245 + 6718464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (5996245 + 6718464 * t) = 8994368 + 10077696 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (8994368 + 10077696 * t) = 4497184 + 5038848 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (4497184 + 5038848 * t) = 2248592 + 2519424 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (2248592 + 2519424 * t) = 1124296 + 1259712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1124296 + 1259712 * t) = 562148 + 629856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (562148 + 629856 * t) = 281074 + 314928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (281074 + 314928 * t) = 140537 + 157464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (140537 + 157464 * t) = 210806 + 236196 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (210806 + 236196 * t) = 105403 + 118098 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (105403 + 118098 * t) = 158105 + 177147 * t) (rfl)))))))))))))))))))))

theorem ray_3655_4096 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Profile P (22 + 32 * (3655 + 4096 * t)) := by
  unfold Profile
  rw [show 10 + 144 * (22 + 32 * (3655 + 4096 * t)) = 16845418 + 18874368 * t by omega,
      show 89 + 1296 * (22 + 32 * (3655 + 4096 * t)) = 151608761 + 169869312 * t by omega]
  exact (label hp (ray_3655_4096_left t)).trans (label hp (ray_3655_4096_right t)).symm

theorem ray_5571_8192_left (t : ℕ) :
    collatzStep^[22] (25674346 + 37748736 * t) = 120485 + 177147 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (25674346 + 37748736 * t) = 12837173 + 18874368 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (12837173 + 18874368 * t) = 19255760 + 28311552 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (19255760 + 28311552 * t) = 9627880 + 14155776 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (9627880 + 14155776 * t) = 4813940 + 7077888 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (4813940 + 7077888 * t) = 2406970 + 3538944 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (2406970 + 3538944 * t) = 1203485 + 1769472 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1203485 + 1769472 * t) = 1805228 + 2654208 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1805228 + 2654208 * t) = 902614 + 1327104 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (902614 + 1327104 * t) = 451307 + 663552 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (451307 + 663552 * t) = 676961 + 995328 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (676961 + 995328 * t) = 1015442 + 1492992 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1015442 + 1492992 * t) = 507721 + 746496 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (507721 + 746496 * t) = 761582 + 1119744 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (761582 + 1119744 * t) = 380791 + 559872 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (380791 + 559872 * t) = 571187 + 839808 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (571187 + 839808 * t) = 856781 + 1259712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (856781 + 1259712 * t) = 1285172 + 1889568 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1285172 + 1889568 * t) = 642586 + 944784 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (642586 + 944784 * t) = 321293 + 472392 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (321293 + 472392 * t) = 481940 + 708588 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (481940 + 708588 * t) = 240970 + 354294 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (240970 + 354294 * t) = 120485 + 177147 * t) (rfl))))))))))))))))))))))

theorem ray_5571_8192_right (t : ℕ) :
    collatzStep^[22] (231069113 + 339738624 * t) = 120485 + 177147 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (231069113 + 339738624 * t) = 346603670 + 509607936 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (346603670 + 509607936 * t) = 173301835 + 254803968 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (173301835 + 254803968 * t) = 259952753 + 382205952 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (259952753 + 382205952 * t) = 389929130 + 573308928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (389929130 + 573308928 * t) = 194964565 + 286654464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (194964565 + 286654464 * t) = 292446848 + 429981696 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (292446848 + 429981696 * t) = 146223424 + 214990848 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (146223424 + 214990848 * t) = 73111712 + 107495424 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (73111712 + 107495424 * t) = 36555856 + 53747712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (36555856 + 53747712 * t) = 18277928 + 26873856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (18277928 + 26873856 * t) = 9138964 + 13436928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (9138964 + 13436928 * t) = 4569482 + 6718464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (4569482 + 6718464 * t) = 2284741 + 3359232 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (2284741 + 3359232 * t) = 3427112 + 5038848 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (3427112 + 5038848 * t) = 1713556 + 2519424 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1713556 + 2519424 * t) = 856778 + 1259712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (856778 + 1259712 * t) = 428389 + 629856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (428389 + 629856 * t) = 642584 + 944784 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (642584 + 944784 * t) = 321292 + 472392 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (321292 + 472392 * t) = 160646 + 236196 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (160646 + 236196 * t) = 80323 + 118098 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (80323 + 118098 * t) = 120485 + 177147 * t) (rfl))))))))))))))))))))))

theorem ray_5571_8192 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Profile P (22 + 32 * (5571 + 8192 * t)) := by
  unfold Profile
  rw [show 10 + 144 * (22 + 32 * (5571 + 8192 * t)) = 25674346 + 37748736 * t by omega,
      show 89 + 1296 * (22 + 32 * (5571 + 8192 * t)) = 231069113 + 339738624 * t by omega]
  exact (label hp (ray_5571_8192_left t)).trans (label hp (ray_5571_8192_right t)).symm

theorem ray_7699_8192_left (t : ℕ) :
    collatzStep^[22] (35480170 + 37748736 * t) = 166502 + 177147 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (35480170 + 37748736 * t) = 17740085 + 18874368 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (17740085 + 18874368 * t) = 26610128 + 28311552 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (26610128 + 28311552 * t) = 13305064 + 14155776 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (13305064 + 14155776 * t) = 6652532 + 7077888 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (6652532 + 7077888 * t) = 3326266 + 3538944 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (3326266 + 3538944 * t) = 1663133 + 1769472 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1663133 + 1769472 * t) = 2494700 + 2654208 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (2494700 + 2654208 * t) = 1247350 + 1327104 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1247350 + 1327104 * t) = 623675 + 663552 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (623675 + 663552 * t) = 935513 + 995328 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (935513 + 995328 * t) = 1403270 + 1492992 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1403270 + 1492992 * t) = 701635 + 746496 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (701635 + 746496 * t) = 1052453 + 1119744 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1052453 + 1119744 * t) = 1578680 + 1679616 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1578680 + 1679616 * t) = 789340 + 839808 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (789340 + 839808 * t) = 394670 + 419904 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (394670 + 419904 * t) = 197335 + 209952 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (197335 + 209952 * t) = 296003 + 314928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (296003 + 314928 * t) = 444005 + 472392 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (444005 + 472392 * t) = 666008 + 708588 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (666008 + 708588 * t) = 333004 + 354294 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (333004 + 354294 * t) = 166502 + 177147 * t) (rfl))))))))))))))))))))))

theorem ray_7699_8192_right (t : ℕ) :
    collatzStep^[22] (319321529 + 339738624 * t) = 166502 + 177147 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (319321529 + 339738624 * t) = 478982294 + 509607936 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (478982294 + 509607936 * t) = 239491147 + 254803968 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (239491147 + 254803968 * t) = 359236721 + 382205952 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (359236721 + 382205952 * t) = 538855082 + 573308928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (538855082 + 573308928 * t) = 269427541 + 286654464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (269427541 + 286654464 * t) = 404141312 + 429981696 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (404141312 + 429981696 * t) = 202070656 + 214990848 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (202070656 + 214990848 * t) = 101035328 + 107495424 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (101035328 + 107495424 * t) = 50517664 + 53747712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (50517664 + 53747712 * t) = 25258832 + 26873856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (25258832 + 26873856 * t) = 12629416 + 13436928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (12629416 + 13436928 * t) = 6314708 + 6718464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (6314708 + 6718464 * t) = 3157354 + 3359232 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (3157354 + 3359232 * t) = 1578677 + 1679616 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1578677 + 1679616 * t) = 2368016 + 2519424 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (2368016 + 2519424 * t) = 1184008 + 1259712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1184008 + 1259712 * t) = 592004 + 629856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (592004 + 629856 * t) = 296002 + 314928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (296002 + 314928 * t) = 148001 + 157464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (148001 + 157464 * t) = 222002 + 236196 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (222002 + 236196 * t) = 111001 + 118098 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (111001 + 118098 * t) = 166502 + 177147 * t) (rfl))))))))))))))))))))))

theorem ray_7699_8192 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Profile P (22 + 32 * (7699 + 8192 * t)) := by
  unfold Profile
  rw [show 10 + 144 * (22 + 32 * (7699 + 8192 * t)) = 35480170 + 37748736 * t by omega,
      show 89 + 1296 * (22 + 32 * (7699 + 8192 * t)) = 319321529 + 339738624 * t by omega]
  exact (label hp (ray_7699_8192_left t)).trans (label hp (ray_7699_8192_right t)).symm

theorem ray_7123_8192_left (t : ℕ) :
    collatzStep^[22] (32825962 + 37748736 * t) = 154046 + 177147 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (32825962 + 37748736 * t) = 16412981 + 18874368 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (16412981 + 18874368 * t) = 24619472 + 28311552 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (24619472 + 28311552 * t) = 12309736 + 14155776 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (12309736 + 14155776 * t) = 6154868 + 7077888 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (6154868 + 7077888 * t) = 3077434 + 3538944 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (3077434 + 3538944 * t) = 1538717 + 1769472 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1538717 + 1769472 * t) = 2308076 + 2654208 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (2308076 + 2654208 * t) = 1154038 + 1327104 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1154038 + 1327104 * t) = 577019 + 663552 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (577019 + 663552 * t) = 865529 + 995328 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (865529 + 995328 * t) = 1298294 + 1492992 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1298294 + 1492992 * t) = 649147 + 746496 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (649147 + 746496 * t) = 973721 + 1119744 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (973721 + 1119744 * t) = 1460582 + 1679616 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1460582 + 1679616 * t) = 730291 + 839808 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (730291 + 839808 * t) = 1095437 + 1259712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1095437 + 1259712 * t) = 1643156 + 1889568 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1643156 + 1889568 * t) = 821578 + 944784 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (821578 + 944784 * t) = 410789 + 472392 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (410789 + 472392 * t) = 616184 + 708588 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (616184 + 708588 * t) = 308092 + 354294 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (308092 + 354294 * t) = 154046 + 177147 * t) (rfl))))))))))))))))))))))

theorem ray_7123_8192_right (t : ℕ) :
    collatzStep^[22] (295433657 + 339738624 * t) = 154046 + 177147 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (295433657 + 339738624 * t) = 443150486 + 509607936 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (443150486 + 509607936 * t) = 221575243 + 254803968 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (221575243 + 254803968 * t) = 332362865 + 382205952 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (332362865 + 382205952 * t) = 498544298 + 573308928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (498544298 + 573308928 * t) = 249272149 + 286654464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (249272149 + 286654464 * t) = 373908224 + 429981696 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (373908224 + 429981696 * t) = 186954112 + 214990848 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (186954112 + 214990848 * t) = 93477056 + 107495424 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (93477056 + 107495424 * t) = 46738528 + 53747712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (46738528 + 53747712 * t) = 23369264 + 26873856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (23369264 + 26873856 * t) = 11684632 + 13436928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (11684632 + 13436928 * t) = 5842316 + 6718464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (5842316 + 6718464 * t) = 2921158 + 3359232 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (2921158 + 3359232 * t) = 1460579 + 1679616 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1460579 + 1679616 * t) = 2190869 + 2519424 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (2190869 + 2519424 * t) = 3286304 + 3779136 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (3286304 + 3779136 * t) = 1643152 + 1889568 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1643152 + 1889568 * t) = 821576 + 944784 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (821576 + 944784 * t) = 410788 + 472392 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (410788 + 472392 * t) = 205394 + 236196 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (205394 + 236196 * t) = 102697 + 118098 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (102697 + 118098 * t) = 154046 + 177147 * t) (rfl))))))))))))))))))))))

theorem ray_7123_8192 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Profile P (22 + 32 * (7123 + 8192 * t)) := by
  unfold Profile
  rw [show 10 + 144 * (22 + 32 * (7123 + 8192 * t)) = 32825962 + 37748736 * t by omega,
      show 89 + 1296 * (22 + 32 * (7123 + 8192 * t)) = 295433657 + 339738624 * t by omega]
  exact (label hp (ray_7123_8192_left t)).trans (label hp (ray_7123_8192_right t)).symm

theorem ray_2739_8192_left (t : ℕ) :
    collatzStep^[22] (12624490 + 37748736 * t) = 177734 + 531441 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (12624490 + 37748736 * t) = 6312245 + 18874368 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (6312245 + 18874368 * t) = 9468368 + 28311552 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (9468368 + 28311552 * t) = 4734184 + 14155776 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (4734184 + 14155776 * t) = 2367092 + 7077888 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (2367092 + 7077888 * t) = 1183546 + 3538944 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1183546 + 3538944 * t) = 591773 + 1769472 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (591773 + 1769472 * t) = 887660 + 2654208 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (887660 + 2654208 * t) = 443830 + 1327104 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (443830 + 1327104 * t) = 221915 + 663552 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (221915 + 663552 * t) = 332873 + 995328 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (332873 + 995328 * t) = 499310 + 1492992 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (499310 + 1492992 * t) = 249655 + 746496 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (249655 + 746496 * t) = 374483 + 1119744 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (374483 + 1119744 * t) = 561725 + 1679616 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (561725 + 1679616 * t) = 842588 + 2519424 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (842588 + 2519424 * t) = 421294 + 1259712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (421294 + 1259712 * t) = 210647 + 629856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (210647 + 629856 * t) = 315971 + 944784 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (315971 + 944784 * t) = 473957 + 1417176 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (473957 + 1417176 * t) = 710936 + 2125764 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (710936 + 2125764 * t) = 355468 + 1062882 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (355468 + 1062882 * t) = 177734 + 531441 * t) (rfl))))))))))))))))))))))

theorem ray_2739_8192_right (t : ℕ) :
    collatzStep^[22] (113620409 + 339738624 * t) = 177734 + 531441 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (113620409 + 339738624 * t) = 170430614 + 509607936 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (170430614 + 509607936 * t) = 85215307 + 254803968 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (85215307 + 254803968 * t) = 127822961 + 382205952 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (127822961 + 382205952 * t) = 191734442 + 573308928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (191734442 + 573308928 * t) = 95867221 + 286654464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (95867221 + 286654464 * t) = 143800832 + 429981696 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (143800832 + 429981696 * t) = 71900416 + 214990848 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (71900416 + 214990848 * t) = 35950208 + 107495424 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (35950208 + 107495424 * t) = 17975104 + 53747712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (17975104 + 53747712 * t) = 8987552 + 26873856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (8987552 + 26873856 * t) = 4493776 + 13436928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (4493776 + 13436928 * t) = 2246888 + 6718464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (2246888 + 6718464 * t) = 1123444 + 3359232 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1123444 + 3359232 * t) = 561722 + 1679616 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (561722 + 1679616 * t) = 280861 + 839808 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (280861 + 839808 * t) = 421292 + 1259712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (421292 + 1259712 * t) = 210646 + 629856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (210646 + 629856 * t) = 105323 + 314928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (105323 + 314928 * t) = 157985 + 472392 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (157985 + 472392 * t) = 236978 + 708588 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (236978 + 708588 * t) = 118489 + 354294 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (118489 + 354294 * t) = 177734 + 531441 * t) (rfl))))))))))))))))))))))

theorem ray_2739_8192 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Profile P (22 + 32 * (2739 + 8192 * t)) := by
  unfold Profile
  rw [show 10 + 144 * (22 + 32 * (2739 + 8192 * t)) = 12624490 + 37748736 * t by omega,
      show 89 + 1296 * (22 + 32 * (2739 + 8192 * t)) = 113620409 + 339738624 * t by omega]
  exact (label hp (ray_2739_8192_left t)).trans (label hp (ray_2739_8192_right t)).symm

theorem ray_4019_8192_left (t : ℕ) :
    collatzStep^[22] (18522730 + 37748736 * t) = 86924 + 177147 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (18522730 + 37748736 * t) = 9261365 + 18874368 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (9261365 + 18874368 * t) = 13892048 + 28311552 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (13892048 + 28311552 * t) = 6946024 + 14155776 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (6946024 + 14155776 * t) = 3473012 + 7077888 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (3473012 + 7077888 * t) = 1736506 + 3538944 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1736506 + 3538944 * t) = 868253 + 1769472 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (868253 + 1769472 * t) = 1302380 + 2654208 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1302380 + 2654208 * t) = 651190 + 1327104 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (651190 + 1327104 * t) = 325595 + 663552 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (325595 + 663552 * t) = 488393 + 995328 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (488393 + 995328 * t) = 732590 + 1492992 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (732590 + 1492992 * t) = 366295 + 746496 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (366295 + 746496 * t) = 549443 + 1119744 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (549443 + 1119744 * t) = 824165 + 1679616 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (824165 + 1679616 * t) = 1236248 + 2519424 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1236248 + 2519424 * t) = 618124 + 1259712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (618124 + 1259712 * t) = 309062 + 629856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (309062 + 629856 * t) = 154531 + 314928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (154531 + 314928 * t) = 231797 + 472392 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (231797 + 472392 * t) = 347696 + 708588 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (347696 + 708588 * t) = 173848 + 354294 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (173848 + 354294 * t) = 86924 + 177147 * t) (rfl))))))))))))))))))))))

theorem ray_4019_8192_right (t : ℕ) :
    collatzStep^[22] (166704569 + 339738624 * t) = 86924 + 177147 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (166704569 + 339738624 * t) = 250056854 + 509607936 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (250056854 + 509607936 * t) = 125028427 + 254803968 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (125028427 + 254803968 * t) = 187542641 + 382205952 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (187542641 + 382205952 * t) = 281313962 + 573308928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (281313962 + 573308928 * t) = 140656981 + 286654464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (140656981 + 286654464 * t) = 210985472 + 429981696 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (210985472 + 429981696 * t) = 105492736 + 214990848 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (105492736 + 214990848 * t) = 52746368 + 107495424 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (52746368 + 107495424 * t) = 26373184 + 53747712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (26373184 + 53747712 * t) = 13186592 + 26873856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (13186592 + 26873856 * t) = 6593296 + 13436928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (6593296 + 13436928 * t) = 3296648 + 6718464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (3296648 + 6718464 * t) = 1648324 + 3359232 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1648324 + 3359232 * t) = 824162 + 1679616 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (824162 + 1679616 * t) = 412081 + 839808 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (412081 + 839808 * t) = 618122 + 1259712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (618122 + 1259712 * t) = 309061 + 629856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (309061 + 629856 * t) = 463592 + 944784 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (463592 + 944784 * t) = 231796 + 472392 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (231796 + 472392 * t) = 115898 + 236196 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (115898 + 236196 * t) = 57949 + 118098 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (57949 + 118098 * t) = 86924 + 177147 * t) (rfl))))))))))))))))))))))

theorem ray_4019_8192 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Profile P (22 + 32 * (4019 + 8192 * t)) := by
  unfold Profile
  rw [show 10 + 144 * (22 + 32 * (4019 + 8192 * t)) = 18522730 + 37748736 * t by omega,
      show 89 + 1296 * (22 + 32 * (4019 + 8192 * t)) = 166704569 + 339738624 * t by omega]
  exact (label hp (ray_4019_8192_left t)).trans (label hp (ray_4019_8192_right t)).symm

theorem ray_6727_8192_left (t : ℕ) :
    collatzStep^[22] (31001194 + 37748736 * t) = 436448 + 531441 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (31001194 + 37748736 * t) = 15500597 + 18874368 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (15500597 + 18874368 * t) = 23250896 + 28311552 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (23250896 + 28311552 * t) = 11625448 + 14155776 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (11625448 + 14155776 * t) = 5812724 + 7077888 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (5812724 + 7077888 * t) = 2906362 + 3538944 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (2906362 + 3538944 * t) = 1453181 + 1769472 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1453181 + 1769472 * t) = 2179772 + 2654208 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (2179772 + 2654208 * t) = 1089886 + 1327104 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1089886 + 1327104 * t) = 544943 + 663552 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (544943 + 663552 * t) = 817415 + 995328 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (817415 + 995328 * t) = 1226123 + 1492992 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1226123 + 1492992 * t) = 1839185 + 2239488 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1839185 + 2239488 * t) = 2758778 + 3359232 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (2758778 + 3359232 * t) = 1379389 + 1679616 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1379389 + 1679616 * t) = 2069084 + 2519424 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (2069084 + 2519424 * t) = 1034542 + 1259712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1034542 + 1259712 * t) = 517271 + 629856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (517271 + 629856 * t) = 775907 + 944784 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (775907 + 944784 * t) = 1163861 + 1417176 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1163861 + 1417176 * t) = 1745792 + 2125764 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1745792 + 2125764 * t) = 872896 + 1062882 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (872896 + 1062882 * t) = 436448 + 531441 * t) (rfl))))))))))))))))))))))

theorem ray_6727_8192_right (t : ℕ) :
    collatzStep^[22] (279010745 + 339738624 * t) = 436448 + 531441 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (279010745 + 339738624 * t) = 418516118 + 509607936 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (418516118 + 509607936 * t) = 209258059 + 254803968 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (209258059 + 254803968 * t) = 313887089 + 382205952 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (313887089 + 382205952 * t) = 470830634 + 573308928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (470830634 + 573308928 * t) = 235415317 + 286654464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (235415317 + 286654464 * t) = 353122976 + 429981696 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (353122976 + 429981696 * t) = 176561488 + 214990848 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (176561488 + 214990848 * t) = 88280744 + 107495424 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (88280744 + 107495424 * t) = 44140372 + 53747712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (44140372 + 53747712 * t) = 22070186 + 26873856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (22070186 + 26873856 * t) = 11035093 + 13436928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (11035093 + 13436928 * t) = 16552640 + 20155392 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (16552640 + 20155392 * t) = 8276320 + 10077696 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (8276320 + 10077696 * t) = 4138160 + 5038848 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (4138160 + 5038848 * t) = 2069080 + 2519424 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (2069080 + 2519424 * t) = 1034540 + 1259712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1034540 + 1259712 * t) = 517270 + 629856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (517270 + 629856 * t) = 258635 + 314928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (258635 + 314928 * t) = 387953 + 472392 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (387953 + 472392 * t) = 581930 + 708588 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (581930 + 708588 * t) = 290965 + 354294 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (290965 + 354294 * t) = 436448 + 531441 * t) (rfl))))))))))))))))))))))

theorem ray_6727_8192 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Profile P (22 + 32 * (6727 + 8192 * t)) := by
  unfold Profile
  rw [show 10 + 144 * (22 + 32 * (6727 + 8192 * t)) = 31001194 + 37748736 * t by omega,
      show 89 + 1296 * (22 + 32 * (6727 + 8192 * t)) = 279010745 + 339738624 * t by omega]
  exact (label hp (ray_6727_8192_left t)).trans (label hp (ray_6727_8192_right t)).symm

theorem ray_8007_8192_left (t : ℕ) :
    collatzStep^[22] (36899434 + 37748736 * t) = 173162 + 177147 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (36899434 + 37748736 * t) = 18449717 + 18874368 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (18449717 + 18874368 * t) = 27674576 + 28311552 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (27674576 + 28311552 * t) = 13837288 + 14155776 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (13837288 + 14155776 * t) = 6918644 + 7077888 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (6918644 + 7077888 * t) = 3459322 + 3538944 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (3459322 + 3538944 * t) = 1729661 + 1769472 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1729661 + 1769472 * t) = 2594492 + 2654208 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (2594492 + 2654208 * t) = 1297246 + 1327104 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1297246 + 1327104 * t) = 648623 + 663552 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (648623 + 663552 * t) = 972935 + 995328 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (972935 + 995328 * t) = 1459403 + 1492992 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1459403 + 1492992 * t) = 2189105 + 2239488 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (2189105 + 2239488 * t) = 3283658 + 3359232 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (3283658 + 3359232 * t) = 1641829 + 1679616 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1641829 + 1679616 * t) = 2462744 + 2519424 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (2462744 + 2519424 * t) = 1231372 + 1259712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1231372 + 1259712 * t) = 615686 + 629856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (615686 + 629856 * t) = 307843 + 314928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (307843 + 314928 * t) = 461765 + 472392 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (461765 + 472392 * t) = 692648 + 708588 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (692648 + 708588 * t) = 346324 + 354294 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (346324 + 354294 * t) = 173162 + 177147 * t) (rfl))))))))))))))))))))))

theorem ray_8007_8192_right (t : ℕ) :
    collatzStep^[22] (332094905 + 339738624 * t) = 173162 + 177147 * t :=
    iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (332094905 + 339738624 * t) = 498142358 + 509607936 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (498142358 + 509607936 * t) = 249071179 + 254803968 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (249071179 + 254803968 * t) = 373606769 + 382205952 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (373606769 + 382205952 * t) = 560410154 + 573308928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (560410154 + 573308928 * t) = 280205077 + 286654464 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (280205077 + 286654464 * t) = 420307616 + 429981696 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (420307616 + 429981696 * t) = 210153808 + 214990848 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (210153808 + 214990848 * t) = 105076904 + 107495424 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (105076904 + 107495424 * t) = 52538452 + 53747712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (52538452 + 53747712 * t) = 26269226 + 26873856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (26269226 + 26873856 * t) = 13134613 + 13436928 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (13134613 + 13436928 * t) = 19701920 + 20155392 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (19701920 + 20155392 * t) = 9850960 + 10077696 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (9850960 + 10077696 * t) = 4925480 + 5038848 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (4925480 + 5038848 * t) = 2462740 + 2519424 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (2462740 + 2519424 * t) = 1231370 + 1259712 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (1231370 + 1259712 * t) = 615685 + 629856 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (615685 + 629856 * t) = 923528 + 944784 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (923528 + 944784 * t) = 461764 + 472392 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (461764 + 472392 * t) = 230882 + 236196 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (230882 + 236196 * t) = 115441 + 118098 * t)
    (iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (115441 + 118098 * t) = 173162 + 177147 * t) (rfl))))))))))))))))))))))

theorem ray_8007_8192 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Profile P (22 + 32 * (8007 + 8192 * t)) := by
  unfold Profile
  rw [show 10 + 144 * (22 + 32 * (8007 + 8192 * t)) = 36899434 + 37748736 * t by omega,
      show 89 + 1296 * (22 + 32 * (8007 + 8192 * t)) = 332094905 + 339738624 * t by omega]
  exact (label hp (ray_8007_8192_left t)).trans (label hp (ray_8007_8192_right t)).symm

/-- Gate-free coverage: 21 out of 8192 j residues in this subfamily. -/
def Covered (j : ℕ) : Prop :=
  j % 2048 = 1203 ∨
  j % 2048 = 1095 ∨
  j % 4096 = 2579 ∨
  j % 4096 = 3763 ∨
  j % 4096 = 3655 ∨
  j % 8192 = 5571 ∨
  j % 8192 = 7699 ∨
  j % 8192 = 7123 ∨
  j % 8192 = 2739 ∨
  j % 8192 = 4019 ∨
  j % 8192 = 6727 ∨
  j % 8192 = 8007

theorem profile_of_covered {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (j : ℕ) (h : Covered j) :
    Profile P (22 + 32 * j) := by
  unfold Covered at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  · rw [show j = 1203 + 2048 * (j / 2048) by omega]
    exact ray_1203_2048 hp (j / 2048)
  · rw [show j = 1095 + 2048 * (j / 2048) by omega]
    exact ray_1095_2048 hp (j / 2048)
  · rw [show j = 2579 + 4096 * (j / 4096) by omega]
    exact ray_2579_4096 hp (j / 4096)
  · rw [show j = 3763 + 4096 * (j / 4096) by omega]
    exact ray_3763_4096 hp (j / 4096)
  · rw [show j = 3655 + 4096 * (j / 4096) by omega]
    exact ray_3655_4096 hp (j / 4096)
  · rw [show j = 5571 + 8192 * (j / 8192) by omega]
    exact ray_5571_8192 hp (j / 8192)
  · rw [show j = 7699 + 8192 * (j / 8192) by omega]
    exact ray_7699_8192 hp (j / 8192)
  · rw [show j = 7123 + 8192 * (j / 8192) by omega]
    exact ray_7123_8192 hp (j / 8192)
  · rw [show j = 2739 + 8192 * (j / 8192) by omega]
    exact ray_2739_8192 hp (j / 8192)
  · rw [show j = 4019 + 8192 * (j / 8192) by omega]
    exact ray_4019_8192 hp (j / 8192)
  · rw [show j = 6727 + 8192 * (j / 8192) by omega]
    exact ray_6727_8192 hp (j / 8192)
  · rw [show j = 8007 + 8192 * (j / 8192) by omega]
    exact ray_8007_8192 hp (j / 8192)

end Collatz.PrincipiaGateFree

namespace Collatz.StepOnGlue

/-! ## Mirror definitions (upstream interface — see the file header) -/

/-- `Q P B`: the one-family comparison. Mirror of
`TriplingOneFamilySparseRequests.Q`, verbatim per spec §0. -/
def Q (P : ℕ → Prop) (B : ℕ) : Prop := P B ↔ P (9 * B - 1)

/- Sparse rank. Mirror of `OneFamilyChainEndToEnd.V`, verbatim per spec §0:
`V c = c` for `c ∈ S`, `V c = 9 * 196609 * c = 1769481 * c` otherwise.
Classical decidability of `S c` is used (see D6 in the header).
NOTE: plain block comment, not a doc comment: a doc comment cannot precede `open ... in`. -/
open Classical in
noncomputable def V (S : ℕ → Prop) (c : ℕ) : ℕ :=
  if S c then c else 1769481 * c

theorem V_eq_of_mem {S : ℕ → Prop} {c : ℕ} (h : S c) : V S c = c := by
  simp [V, h]

theorem V_eq_of_not_mem {S : ℕ → Prop} {c : ℕ} (h : ¬ S c) :
    V S c = 1769481 * c := by
  simp [V, h]

/-- `Below`: the used form of `TriplingAgreementBelowWith V P B` per spec §0:
`Q P c` for every admitted `c` (`0 < c`, `c % 9 = 1`) with `V c < B`.
Exact upstream unfolding unlocated (O-8); see the file header. -/
def TriplingAgreementBelowWith (V : ℕ → ℕ) (P : ℕ → Prop) (B : ℕ) : Prop :=
  ∀ c, 0 < c → c % 9 = 1 → V c < B → Q P c

/-- Mirror of `OneFamilyResidual.StepOn`, with `collatzStep` in place of
upstream `shortcutStep` (pending step_alignment, §3.7 / D4). -/
def StepOn (S : ℕ → Prop) (R : ℕ → Prop) : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (collatzStep n)) →
    ∀ B, 0 < B → S B → R B →
      TriplingAgreementBelowWith (V S) P B → Q P B

/-- The admitted version of upstream `q_of_sparse_below`, proved from the
mirror definitions. The spec-signature version (arbitrary `c ∈ S`) is exactly
this lemma plus the open admittedness fact `∀ c, S c → 0 < c ∧ c % 9 = 1`
(see D3 in the header); it is threaded as hypothesis `hq` below. -/
theorem q_of_sparse_below_of_admitted {S : ℕ → Prop} {P : ℕ → Prop} {B c : ℕ}
    (hSc : S c) (hlt : c < B) (hadm : 0 < c ∧ c % 9 = 1)
    (below : TriplingAgreementBelowWith (V S) P B) :
    P c ↔ P (9 * c - 1) := by
  have hVc : V S c = c := V_eq_of_mem hSc
  exact below c hadm.1 hadm.2 (by rw [hVc]; exact hlt)

/-- `AdjacentPaid` (§1.1 B): the uniform existential version. Note it is an
infinite predicate (existential over all `j`); proving `StepOn Discharged`
for it uniformly is blocked on a uniform payment argument, which does not
exist — version (A) `DischargedFin` below is the honest near-term target.
`S` / `Residual11` are explicit parameters (NOT section variables: section
variables are only included in a definition when directly mentioned in its
body, so `Discharged`/`R_new` would otherwise silently take different
parameter lists). -/
def AdjacentPaid (S Residual11 : ℕ → Prop) (B : ℕ) : Prop :=
  ∃ j, B = 3178 + 4608 * j ∧ Collatz.PrincipiaAdjacent.Covered j ∧
    S B ∧ Residual11 B ∧ S (298 + 432 * j)

/-- `GateFree` (§1.1 B). -/
def GateFree (S Residual11 : ℕ → Prop) (B : ℕ) : Prop :=
  ∃ j, Collatz.PrincipiaGateFree.Covered j ∧
    B = 10 + 144 * (22 + 32 * j) ∧ S B ∧ Residual11 B

/-- `Discharged` (§1.1 B). -/
def Discharged (S Residual11 : ℕ → Prop) (B : ℕ) : Prop :=
  AdjacentPaid S Residual11 B ∨ GateFree S Residual11 B

/-- `R_new` (§1.2). -/
def R_new (S Residual11 : ℕ → Prop) (B : ℕ) : Prop :=
  Residual11 B ∧ ¬ Discharged S Residual11 B

/-- The 47 paid parents `b(j) = 3178 + 4608 * j`, in the spec §2.3 table order.
Values verified against `b(j) = 3178 + 4608 * j` for the 47 `j`'s (see
`LEAN-BOTTLENECK.md`). -/
def Paid47 : List ℕ :=
  [98084458, 110913130, 133916266, 30637162, 280132714, 219016810, 233868394,
   361270378, 15638122, 39525994, 145989226, 151002730, 156311146, 250093162,
   299638378, 345644650, 382803562, 432643690, 469507690, 504307306, 12905578,
   108457066, 120253546, 124382314, 267709546, 426962026, 493022314, 554364010,
   1000270954, 1016196202, 120401002, 311503978, 717302890, 1075915882,
   1203317866, 1330719850, 1585523818, 1840327786, 100227178, 266557546,
   1006196842, 1204377706, 1430870122, 163905130, 962526826, 1767046762,
   1940455018]

/-- The two gate-free parents (§1.1 A / §2.5). -/
def GateFree2 : List ℕ := [81044074, 112396906]

/-- `DischargedFin` (§1.1 A): the finite in-window version — the only one
currently dischargeable in principle. -/
def DischargedFin (B : ℕ) : Prop := B ∈ Paid47 ∨ B ∈ GateFree2

/-- Finite version of `R_new`. -/
def R_newFin (Residual11 : ℕ → Prop) (B : ℕ) : Prop :=
  Residual11 B ∧ ¬ DischargedFin B

section Glue

variable (S : ℕ → Prop) (Residual11 : ℕ → Prop)

/-- One-step extension of an iterate (local copy of the vendored helpers —
`iterStep` is `private` in the vendored namespaces, so the glue namespace
carries its own). -/
private theorem iterStep {n x y z : ℕ}
    (h : collatzStep x = y) (h' : collatzStep^[n] y = z) :
    collatzStep^[n + 1] x = z := by
  rw [Function.iterate_succ_apply, h, h']

/-- Invariance transport along an iterate (local copy; see `iterStep`). -/
private theorem label {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    {n x y : ℕ} (h : collatzStep^[n] x = y) : P x ↔ P y := by
  subst y
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (hp x).trans ih

/-! ### Uniform meeting identity (§3.4) and the arms (L4, §3.2) -/

/-- Uniform meeting identity (§3.4): `T⁵(b(j)) = b₀(j)` for ALL `j`.
Parity pattern even, odd, even, even, even is `j`-independent; the five
steps are the first five steps of `large_left` in `PrincipiaAdjacent`.
Replay-checked at 13 spot `j`'s in the spec (U5); proved here for all `j`.
This collapses the meeting component of all 47 per-case certificates (and
the 8, and the 222 survivors' `T⁵(b) = b₀` step) into one theorem. It does
NOT by itself give `S(b₀)` or `Residual11(b)` — those stay per-case. -/
theorem meeting_five (j : ℕ) :
    collatzStep^[5] (3178 + 4608 * j) = 298 + 432 * j :=
  iterStep (by unfold collatzStep; split <;> omega :
    collatzStep (3178 + 4608 * j) = 1589 + 2304 * j)
  (iterStep (by unfold collatzStep; split <;> omega :
    collatzStep (1589 + 2304 * j) = 2384 + 3456 * j)
  (iterStep (by unfold collatzStep; split <;> omega :
    collatzStep (2384 + 3456 * j) = 1192 + 1728 * j)
  (iterStep (by unfold collatzStep; split <;> omega :
    collatzStep (1192 + 1728 * j) = 596 + 864 * j)
  (iterStep (by unfold collatzStep; split <;> omega :
    collatzStep (596 + 864 * j) = 298 + 432 * j) (rfl)))))

/-- First arm: `T⁴(b₀(j)) = 56 + 81 * j =: arm1` (spec §0). -/
theorem arm1 (j : ℕ) : collatzStep^[4] (298 + 432 * j) = 56 + 81 * j :=
  iterStep (by unfold collatzStep; split <;> omega :
    collatzStep (298 + 432 * j) = 149 + 216 * j)
  (iterStep (by unfold collatzStep; split <;> omega :
    collatzStep (149 + 216 * j) = 224 + 324 * j)
  (iterStep (by unfold collatzStep; split <;> omega :
    collatzStep (224 + 324 * j) = 112 + 162 * j)
  (iterStep (by unfold collatzStep; split <;> omega :
    collatzStep (112 + 162 * j) = 56 + 81 * j) (rfl))))

/-- Second arm: `T⁴(9 * b₀(j) - 1) = 4526 + 6561 * j =: arm2` (spec §0).
This is `small_right` in `PrincipiaAdjacent`, reused directly. -/
theorem arm2 (j : ℕ) :
    collatzStep^[4] (2681 + 3888 * j) = 4526 + 6561 * j :=
  Collatz.PrincipiaAdjacent.small_right j

/-- L4 (arms normalisation, §3.2) — PROVED HERE: `Q P b₀` is exactly the arm
comparison `P (56 + 81 * j) ↔ P (4526 + 6561 * j)`. The spec records L4 as
"proved in source inside `adjacent`"; this is the standalone proof, via
`label` on the two arm identities. -/
theorem arms_normalisation {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (j : ℕ) :
    (P (298 + 432 * j) ↔ P (9 * (298 + 432 * j) - 1)) ↔
    (P (56 + 81 * j) ↔ P (4526 + 6561 * j)) := by
  rw [show 9 * (298 + 432 * j) - 1 = 2681 + 3888 * j by omega]
  constructor
  · intro h
    exact (label hp (arm1 j)).symm.trans (h.trans (label hp (arm2 j)))
  · intro h
    exact (label hp (arm1 j)).trans (h.trans (label hp (arm2 j)).symm)

/-! ### The per-case glue lemmas (§1.4) -/

/- `stepon_of_paid` (§1.4), exactly as specified, with the two arithmetic
conversions the spec's sketch omits (D1) now in the proof. `hq` is the
upstream lemma `q_of_sparse_below` as an explicit hypothesis (D3); at
landing it is discharged by the import of `OneFamilyStepBridge`. `hR` is
part of the `Discharged`-membership shape and is not used by the `Q`-proof
(D5). NOTE: plain block comment, not a doc comment: a doc comment cannot precede
`set_option ... in`. -/
set_option linter.unusedVariables false in
theorem stepon_of_paid {P : ℕ → Prop}
    (hq : ∀ {P : ℕ → Prop} {B c : ℕ},
      S B → S c → c < B → TriplingAgreementBelowWith (V S) P B →
        (P c ↔ P (9 * c - 1)))
    (hp : ∀ n, P n ↔ P (collatzStep n)) (j : ℕ)
    (hcov : Collatz.PrincipiaAdjacent.Covered j)
    (hS : S (3178 + 4608 * j))
    (hR : Residual11 (3178 + 4608 * j))
    (hS0 : S (298 + 432 * j))
    (below : TriplingAgreementBelowWith (V S) P (3178 + 4608 * j)) :
    Q P (3178 + 4608 * j) := by
  -- Q P b₀ from Below: b₀ ∈ S, b₀ < b, so V b₀ = b₀ < b = V b.
  have hQ0 : P (298 + 432 * j) ↔ P (9 * (298 + 432 * j) - 1) :=
    hq hS hS0 (by omega) below
  -- Profile P (2 + 3j) is Q P b₀, by the arithmetic identities in §0.
  have hsmall : Collatz.PrincipiaAdjacent.Profile P (2 + 3 * j) := by
    rw [show 9 * (298 + 432 * j) - 1 = 2681 + 3888 * j by omega] at hQ0
    unfold Collatz.PrincipiaAdjacent.Profile
    rw [show 10 + 144 * (2 + 3 * j) = 298 + 432 * j by omega,
        show 89 + 1296 * (2 + 3 * j) = 2681 + 3888 * j by omega]
    exact hQ0
  -- Adjacent P j from hcov; then profile_of_adjacent_and_small closes Q P b.
  have hprof : Collatz.PrincipiaAdjacent.Profile P (22 + 32 * j) :=
    Collatz.PrincipiaAdjacent.profile_of_adjacent_and_small hp j hsmall
      (Collatz.PrincipiaAdjacent.adjacent_of_covered hp j hcov)
  unfold Collatz.PrincipiaAdjacent.Profile at hprof
  rw [show 10 + 144 * (22 + 32 * j) = 3178 + 4608 * j by omega,
      show 89 + 1296 * (22 + 32 * j) = 28601 + 41472 * j by omega] at hprof
  show P (3178 + 4608 * j) ↔ P (9 * (3178 + 4608 * j) - 1)
  rw [show 9 * (3178 + 4608 * j) - 1 = 28601 + 41472 * j by omega]
  exact hprof

/- `stepon_of_gatefree` (§1.4), exactly as specified. No `Below` use at all
(D5): `hS`, `hR`, `below` are membership-shape hypotheses, unused by the
proof. The `Profile` → `Q` conversion the spec's sketch omits (D2) is in
the proof. NOTE: plain block comment, not a doc comment: a doc comment cannot precede
`set_option ... in`. -/
set_option linter.unusedVariables false in
theorem stepon_of_gatefree {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (j : ℕ)
    (hcov : Collatz.PrincipiaGateFree.Covered j)
    (hS : S (10 + 144 * (22 + 32 * j)))
    (hR : Residual11 (10 + 144 * (22 + 32 * j)))
    (below : TriplingAgreementBelowWith (V S) P (10 + 144 * (22 + 32 * j))) :
    Q P (10 + 144 * (22 + 32 * j)) := by
  -- Profile P (22 + 32j) is Q P B; profile_of_covered needs no Below.
  have hprof : Collatz.PrincipiaAdjacent.Profile P (22 + 32 * j) :=
    Collatz.PrincipiaGateFree.profile_of_covered hp j hcov
  unfold Collatz.PrincipiaAdjacent.Profile at hprof
  show P (10 + 144 * (22 + 32 * j)) ↔
    P (9 * (10 + 144 * (22 + 32 * j)) - 1)
  rw [show 9 * (10 + 144 * (22 + 32 * j)) - 1 = 89 + 1296 * (22 + 32 * j) by omega]
  exact hprof

/-! ### The discharged set and R_new (§1.1–§1.3) -/

/-- (T2) Glue: discharging a set splits `StepOn` over `Residual11`.
Pure logic; no computation. (§1.3) -/
theorem stepOn_residual11_of_discharged_and_new
    (hdis : StepOn S (Discharged S Residual11))
    (hnew : StepOn S (R_new S Residual11)) :
    StepOn S Residual11 := by
  intro P hp B pB hS hR below
  by_cases hD : Discharged S Residual11 B
  · exact hdis P hp B pB hS hD below
  · exact hnew P hp B pB hS ⟨hR, hD⟩ below

/-- (T3) Restriction the other way (trivial). (§1.3) -/
theorem stepOn_new_of_stepOn_residual11
    (h : StepOn S Residual11) :
    StepOn S (R_new S Residual11) :=
  fun P hp B pB hS ⟨hR, _⟩ below => h P hp B pB hS hR below

end Glue

/-! ### What remains open (exact statements — see `LEAN-BOTTLENECK.md` §5)

T1 `stepon_discharged : StepOn S Discharged` (version A: `StepOn S
DischargedFin`) is NOT stated as a theorem here: it needs the 49 per-case
certificates (47 paid `j`'s + 2 gate-free parents, each proving `S(B)`,
`S(B₀)`, `Residual11(B)` in the StrictResidual11 pattern), each applied via
`stepon_of_paid` / `stepon_of_gatefree` above. That is a separate 49×
workload; the first one is the smallest paid certificate, j = 2800
(`(112,128)`, B = 12,905,578, b₀ = 1,209,898).

T4 `collatz_iff_stepOn_new` is NOT stated here: it needs
`collatz_iff_stepOn_residual11`, whose independent compilation / axiom audit
is PENDING (§3.3 — 549-file closure vs 9 for Profile214).

L3 (OPEN, §3.1) — strong induction from no-blockers-through-N. Lean shape:
  -- with BlockingSource as in BACKWARD-M1-CONTINGENCY.md:
  --   BlockingSource (B n : ℕ) : Prop :=
  --     n > 1 ∧ drops n (Nat.size n) n = false ∧
  --       ∃ c, (an actual request at source n has parent c) ∧ c ≥ B
  --   no-blockers-through-N (B N : ℕ) : Prop :=
  --     ∀ n, 1 < n → n ≤ N → ¬ BlockingSource B n
  -- L3 : ∀ {P : ℕ → Prop}, (∀ n, P n ↔ P (collatzStep n)) →
  --   ∀ {B N : ℕ}, no-blockers-through-N B N →
  --     ∀ n, 0 < n → n ≤ N → (P n ↔ P 1)
  -- Proof sketch on record: via `drops_sound` + `SourceRule` + `RayBounds` +
  -- `Below`. Missing: the Lean proof. It is the step that turns the M1
  -- blocker scan (a finite computation per B) into a usable induction
  -- hypothesis. Caveat on record: do NOT treat `S` as a finite union of APs
  -- without proving the `Nat.size`-dependent pruning reduction.
  -- Smallest next lemma after the glue (for L3): `drops_sound` — a single
  -- `drops`-certified descent from `n` to a paid label yields
  -- `P n ↔ P 1` given `Below`; its exact statement needs the upstream
  -- `drops` / `SourceRule` / `RayBounds` definitions quoted from the
  -- Principia closure (not available in this standalone file).

L5 (OPEN, §3.2) — Q(b₀) recovery from paid orbit representatives. Lean shape:
  -- L5 : ∀ {P : ℕ → Prop}, (∀ n, P n ↔ P (collatzStep n)) → ∀ (j : ℕ),
  --   (hL3 : ∀ n, 0 < n → n ≤ N → (P n ↔ P 1)) →
  --   (hrep1 : ∃ s₁ m₁, s₁ ≤ 105 ∧ collatzStep^[s₁] m₁ = 56 + 81 * j ∧
  --      0 < m₁ ∧ m₁ ≤ N) →
  --   (hrep2 : ∃ s₂ m₂, 13 ≤ s₂ ∧ s₂ ≤ 154 ∧
  --      collatzStep^[s₂] m₂ = 4526 + 6561 * j ∧ 0 < m₂ ∧ m₂ ≤ N) →
  --   Q P (298 + 432 * j)
  -- where N = n* − 1, n* the smallest blocker source for B = 3178 + 4608 * j
  -- (per-survivor data: s₁ ∈ [0, 105], s₂ ∈ [13, 154]; m₁, m₂ < b₀ < b in
  -- all 222; n* = 53,359 at j = 640, saturating at 497,991 / 497,823 for
  -- large B — BACKWARD-M1-CONTINGENCY.md). Depends on L3 + L4; L4 is proved
  -- above as `arms_normalisation`. L6 (Q(b) closure via `adjacent` +
  -- coalescence, GIVEN Q(b₀)) is proved in source — its application via L5
  -- is what is open.
  -- Smallest next lemma after the glue (for L5, given L3): `rep_to_one` —
  --   rep_to_one : (∀ n, 0 < n → n ≤ N → (P n ↔ P 1)) →
  --     ∀ s m arm, collatzStep^[s] m = arm → 0 < m → m ≤ N → (P arm ↔ P 1)
  --   (`label` + hL3; three lines). Then L5 = `rep_to_one` × 2 +
  --   `arms_normalisation`. The per-survivor representative data itself
  --   (the 222 × (s₁, m₁, s₂, m₂) table) is computational (U1) and is NOT
  --   part of this lemma.
-/

end Collatz.StepOnGlue

/-! ## Transitive axiom audit -/

#print axioms Collatz.StepOnGlue.stepon_of_paid
#print axioms Collatz.StepOnGlue.stepon_of_gatefree
#print axioms Collatz.StepOnGlue.meeting_five
#print axioms Collatz.StepOnGlue.arm1
#print axioms Collatz.StepOnGlue.arm2
#print axioms Collatz.StepOnGlue.arms_normalisation
#print axioms Collatz.StepOnGlue.q_of_sparse_below_of_admitted
#print axioms Collatz.StepOnGlue.stepOn_residual11_of_discharged_and_new
#print axioms Collatz.StepOnGlue.stepOn_new_of_stepOn_residual11
#print axioms Collatz.PrincipiaAdjacent.adjacent_of_covered
#print axioms Collatz.PrincipiaAdjacent.profile_of_adjacent_and_small
#print axioms Collatz.PrincipiaGateFree.profile_of_covered
