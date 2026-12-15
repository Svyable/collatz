import PaidMach
import Std.Tactic

/-! # Landing-identification checks (mirror setting)

What "landing" can and cannot mean here, with exact labels:

* LEAN-CHECKED here, against the vendored mirror definitions of the
  T1 packet (`PaidGlue` / `PaidMach`, merged #87):
  1. `PaidCerts.T = collatzStep` pointwise (definitional): the
     machinery's shortcut map is the glue's shortcut map.
  2. Every ray in the vendored 18,822-ray table has
     `b % 144 = 10`, `d % 144 = 0`, `0 < b` (kernel `decide` over
     the table). Hence `S c → c % 144 = 10 ∧ 0 < c`, in particular
     `S c → 0 < c ∧ c % 9 = 1` (admittedness). This closes
     discrepancy D3 of `PaidGlue`: the spec-signature
     `q_of_sparse_below` is now proved in the mirror with no `hq`
     hypothesis (`q_of_sparse_below_mirror`).
  3. `test4 B = false` for `B < 196609` (every component needs a
     paid label `196609 * positive ≤ B`). Hence the mirror form
     `test4 B` and the upstream-shaped form `test4 (B / 144)` agree
     (both `false`) in that range, and the two `Residual11` shapes
     coincide there.
  4. `Profile P k ↔ Q P (10 + 144 * k)` (arithmetic identity).
* COMPUTATIONAL (exact replay, `landing_checks.py`): textual
  identification of the mirror `collatzStep` with
  `Collatz/Engine.lean`'s, of the vendored
  `PrincipiaAdjacent`/`PrincipiaGateFree` sections with the repo
  files (modulo the documented mechanical changes), ray-table
  statistics, and `test4 (B / 144) = false` for all 49 discharged
  parents (so mirror/upstream-shaped `Residual11` agree on the
  discharged set; the mirror side is Lean-checked per certificate).
* NOT established here (residual, unchanged): identification with
  the upstream Principia definitions at the pinned commit
  (`shortcutStep`, `TriplingMersenneSupport.S`, upstream `V`/`Below`
  unfoldings, upstream `test4` at `B / 144` for general `B`,
  `collatz_iff_stepOn_residual11`). No upstream import exists in
  this repo; that landing is the pinned-build audit route. No
  Collatz claim anywhere.
-/

namespace LandingChecks

open Collatz.StepOnGlue

/-- (1) The machinery map is the glue map, definitionally. -/
theorem T_eq_collatzStep (n : ℕ) : PaidCerts.T n = collatzStep n := rfl

/- (2a) Ray-table landing data, kernel-checked over all 18,822
vendored rays: every parent progression is `10 mod 144` with stride
`0 mod 144` and positive base. (Plain comment: a doc comment cannot
precede `set_option ... in`.) -/
set_option maxRecDepth 100000 in
theorem rays_landing :
    PaidCerts.rays.all (fun r =>
      decide (r.2.2.1 % 144 = 10 ∧ r.2.2.2 % 144 = 0 ∧ 0 < r.2.2.1))
      = true := by
  decide

/-- (2b) Every sparse parent is `10 mod 144` and positive. -/
theorem S_mod144 {c : ℕ} (hc : PaidCerts.S c) :
    c % 144 = 10 ∧ 0 < c := by
  obtain ⟨r, hr_mem, hr_hit⟩ := by
    have h : PaidCerts.inS c = true := hc
    unfold PaidCerts.inS at h
    rwa [List.any_eq_true] at h
  obtain ⟨t, -, ht⟩ := by
    unfold PaidCerts.rayHits at hr_hit
    rwa [List.any_eq_true] at hr_hit
  simp only [Bool.and_eq_true, beq_iff_eq] at ht
  have hr : r.2.2.1 % 144 = 10 ∧ r.2.2.2 % 144 = 0 ∧ 0 < r.2.2.1 := by
    have hall := List.all_eq_true.mp rays_landing r hr_mem
    exact of_decide_eq_true hall
  obtain ⟨k, hd⟩ : ∃ k, r.2.2.2 = 144 * k :=
    ⟨r.2.2.2 / 144, by omega⟩
  have hc_eq : c = r.2.2.1 + 144 * (k * t) := by
    rw [ht.1, hd, Nat.mul_assoc]
  obtain ⟨hb, -, hbpos⟩ := hr
  constructor <;> omega

/-- (2c) Admittedness of sparse parents: the exact fact D3 of
`PaidGlue` flagged as missing in the mirror. -/
theorem S_admitted {c : ℕ} (hc : PaidCerts.S c) :
    0 < c ∧ c % 9 = 1 := by
  have h := S_mod144 hc
  constructor <;> omega

/-- (2d) Spec-signature `q_of_sparse_below`, proved in the mirror
with no threaded `hq` hypothesis: admittedness now comes from the
ray table itself. (Upstream, this is `OneFamilyStepBridge`'s
lemma; identifying the two statements is the residual upstream
landing, not claimed here.) -/
theorem q_of_sparse_below_mirror {P : ℕ → Prop} {B c : ℕ}
    (_hB : PaidCerts.S B) (hc : PaidCerts.S c) (hlt : c < B)
    (below : TriplingAgreementBelowWith (V PaidCerts.S) P B) :
    P c ↔ P (9 * c - 1) :=
  q_of_sparse_below_of_admitted hc hlt (S_admitted hc) below

/-- (3a) No paid label fits below `196609`, so `forwardCheck`
cannot fire. -/
theorem forwardCheck_false_of_lt {B x : ℕ} (hB : B < 196609) :
    PaidCerts.forwardCheck B x = false := by
  unfold PaidCerts.forwardCheck
  rw [Bool.eq_false_iff, Ne, List.any_eq_true]
  rintro ⟨j, -, hj⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
  omega

/-- (3b) Same for `bank`. -/
theorem bank_false_of_lt {B Z : ℕ} (hB : B < 196609) :
    PaidCerts.bank B Z = false := by
  unfold PaidCerts.bank
  rw [Bool.eq_false_iff, Ne, List.any_eq_true]
  rintro ⟨d, -, hd⟩
  rw [List.any_eq_true] at hd
  obtain ⟨h, -, hh⟩ := hd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  omega

/-- (3c) Same for `paidReaches`. -/
theorem paidReaches_false_of_lt {B v : ℕ} (hB : B < 196609) :
    PaidCerts.paidReaches B v = false := by
  unfold PaidCerts.paidReaches
  rw [Bool.eq_false_iff, Ne, List.any_eq_true]
  rintro ⟨y, -, hy⟩
  rw [List.any_eq_true] at hy
  obtain ⟨j, -, hj⟩ := hy
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
  omega

/-- (3d) `test4` is identically `false` below the paid-label
multiplier. -/
theorem test4_false_of_lt {B : ℕ} (hB : B < 196609) :
    PaidCerts.test4 B = false := by
  unfold PaidCerts.test4
  rw [forwardCheck_false_of_lt hB, forwardCheck_false_of_lt hB,
    bank_false_of_lt hB, bank_false_of_lt hB,
    paidReaches_false_of_lt hB, paidReaches_false_of_lt hB]
  rfl

/-- Upstream-shaped `Residual11`: `test4 (B / 144)` in place of the
mirror `test4 B`, same Class11 clause. This is a *shape* for the
landing comparison; upstream `test4` itself is not imported. -/
def Residual11UpstreamShape (B : ℕ) : Prop :=
  PaidCerts.test4 (B / 144) = false ∧ (B - 10) / 144 % 19683 ≠ 12374

/-- (3e) The two `Residual11` shapes coincide below `196609`
(both `test4` values are `false` there). For general `B` they are
*not* identified here; on the 49 discharged parents they agree by
exact computational replay (`landing_checks.py`) plus the
Lean-checked mirror certificates. -/
theorem residual11_shapes_agree_of_lt {B : ℕ} (hB : B < 196609) :
    PaidCerts.Residual11 B ↔ Residual11UpstreamShape B := by
  unfold PaidCerts.Residual11 Residual11UpstreamShape
  rw [test4_false_of_lt hB, test4_false_of_lt (by omega)]

/-- (4) `Profile` is `Q` at `10 + 144 * k`. -/
theorem profile_iff_Q {P : ℕ → Prop} (k : ℕ) :
    Collatz.PrincipiaAdjacent.Profile P k ↔ Q P (10 + 144 * k) := by
  unfold Collatz.PrincipiaAdjacent.Profile Q
  rw [show 9 * (10 + 144 * k) - 1 = 89 + 1296 * k by omega]

end LandingChecks

#print axioms LandingChecks.S_mod144
#print axioms LandingChecks.q_of_sparse_below_mirror
#print axioms LandingChecks.test4_false_of_lt
#print axioms LandingChecks.residual11_shapes_agree_of_lt
