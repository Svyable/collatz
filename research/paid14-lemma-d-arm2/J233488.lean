import Test4Check

/-! # Paid discharge, j = 233488 (B = 1075915882, B₀ = 100867114)

One of the 47 paid certificates through the StepOn glue. Imports the
compiled machinery (`PaidMach.olean`); this file carries only this j's
certificates. `S(1075915882)` via ray 1724 at t=539
(source 268978971 survives); `S(100867114)` via ray
0 at t=700465 (source 403468455
survives); `Residual11(1075915882)` by reflected checker `test4_false_of` (see `Test4Check.lean`; sweep bound
`B / 196609 = 5472`) and Class11 false
(`k % 19683 = 11781`); `Covered 233488` (`233488 % 256 = 16`);
`T⁵(B) = B₀` is the uniform `meeting_five`. See `J2800.md` for the
build record. Standalone check (from this directory, machinery compiled):

  LEAN_PATH=. lean -DwarningAsError=true J233488.lean
-/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem ray0_mem : ((615, 576, 154, 144) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 0) (by rfl)

set_option maxRecDepth 100000 in
theorem ray1724_mem : ((738075, 497664, 2952298, 1990656) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 1724) (by rfl)

theorem inS_B_j233488 : inS 1075915882 = true := by
  have h : rayHits (738075, 497664, 2952298, 1990656) 1075915882 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨539, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, ray1724_mem, h⟩

theorem inS_B0_j233488 : inS 100867114 = true := by
  have h : rayHits (615, 576, 154, 144) 100867114 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨700465, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, ray0_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j233488 : Residual11 1075915882 := by
  show test4 1075915882 = false ∧ (1075915882 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

/-- **Discharge, j = 233488.** `Q P 1075915882` from shortcut-invariance of `P`
and `Below` at `1075915882` — no `hq` hypothesis: the `q_of_sparse_below` use
is discharged for this instance by `stepon_of_paid_admitted`. -/
theorem q_paid_j233488 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 1075915882) :
    Collatz.StepOnGlue.Q P 1075915882 :=
  stepon_of_paid_admitted hp 233488
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j233488 residual11_j233488 inS_B0_j233488 below

/-- Same discharge as a direct application of `stepon_of_paid` as written,
with its `hq` hypothesis carried explicitly. -/
theorem stepon_of_paid_j233488 {P : ℕ → Prop}
    (hq : ∀ {P : ℕ → Prop} {B c : ℕ},
      S B → S c → c < B →
        Collatz.StepOnGlue.TriplingAgreementBelowWith
          (Collatz.StepOnGlue.V S) P B → (P c ↔ P (9 * c - 1)))
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 1075915882) :
    Collatz.StepOnGlue.Q P 1075915882 :=
  Collatz.StepOnGlue.stepon_of_paid (S := S) (Residual11 := Residual11)
    hq hp 233488 (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j233488 residual11_j233488 inS_B0_j233488 below

/-- `B = 1075915882` is in the finite discharged set. -/
theorem discharged_fin_j233488 : Collatz.StepOnGlue.DischargedFin 1075915882 := by
  show 1075915882 ∈ Collatz.StepOnGlue.Paid47 ∨
    1075915882 ∈ Collatz.StepOnGlue.GateFree2
  exact Or.inl (by decide)

end PaidCerts

/-! ## Transitive axiom audit -/

#print axioms PaidCerts.inS_B_j233488
#print axioms PaidCerts.inS_B0_j233488
#print axioms PaidCerts.residual11_j233488
#print axioms PaidCerts.q_paid_j233488
#print axioms PaidCerts.stepon_of_paid_j233488
#print axioms PaidCerts.discharged_fin_j233488
