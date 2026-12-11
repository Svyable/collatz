import Test4Check

/-! # Paid discharge, j = 383473 (B = 1767046762, B₀ = 165660634)

One of the 47 paid certificates through the StepOn glue. Imports the
compiled machinery (`PaidMach.olean`); this file carries only this j's
certificates. `S(1767046762)` via ray 7871 at t=20
(source 10907695 survives); `S(165660634)` via ray
0 at t=1150420 (source 662642535
survives); `Residual11(1767046762)` by reflected checker `test4_false_of` (see `Test4Check.lean`; sweep bound
`B / 196609 = 8987`) and Class11 false
(`k % 19683 = 8649`); `Covered 383473` (`383473 % 256 = 241`);
`T⁵(B) = B₀` is the uniform `meeting_five`. See `J2800.md` for the
build record. Standalone check (from this directory, machinery compiled):

  LEAN_PATH=. lean -DwarningAsError=true J383473.lean
-/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem ray0_mem : ((615, 576, 154, 144) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 0) (by rfl)

set_option maxRecDepth 100000 in
theorem ray7871_mem : ((954415, 497664, 154615402, 80621568) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 7871) (by rfl)

theorem inS_B_j383473 : inS 1767046762 = true := by
  have h : rayHits (954415, 497664, 154615402, 80621568) 1767046762 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨20, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, ray7871_mem, h⟩

theorem inS_B0_j383473 : inS 165660634 = true := by
  have h : rayHits (615, 576, 154, 144) 165660634 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨1150420, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, ray0_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j383473 : Residual11 1767046762 := by
  show test4 1767046762 = false ∧ (1767046762 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

/-- **Discharge, j = 383473.** `Q P 1767046762` from shortcut-invariance of `P`
and `Below` at `1767046762` — no `hq` hypothesis: the `q_of_sparse_below` use
is discharged for this instance by `stepon_of_paid_admitted`. -/
theorem q_paid_j383473 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 1767046762) :
    Collatz.StepOnGlue.Q P 1767046762 :=
  stepon_of_paid_admitted hp 383473
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j383473 residual11_j383473 inS_B0_j383473 below

/-- Same discharge as a direct application of `stepon_of_paid` as written,
with its `hq` hypothesis carried explicitly. -/
theorem stepon_of_paid_j383473 {P : ℕ → Prop}
    (hq : ∀ {P : ℕ → Prop} {B c : ℕ},
      S B → S c → c < B →
        Collatz.StepOnGlue.TriplingAgreementBelowWith
          (Collatz.StepOnGlue.V S) P B → (P c ↔ P (9 * c - 1)))
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 1767046762) :
    Collatz.StepOnGlue.Q P 1767046762 :=
  Collatz.StepOnGlue.stepon_of_paid (S := S) (Residual11 := Residual11)
    hq hp 383473 (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j383473 residual11_j383473 inS_B0_j383473 below

/-- `B = 1767046762` is in the finite discharged set. -/
theorem discharged_fin_j383473 : Collatz.StepOnGlue.DischargedFin 1767046762 := by
  show 1767046762 ∈ Collatz.StepOnGlue.Paid47 ∨
    1767046762 ∈ Collatz.StepOnGlue.GateFree2
  exact Or.inl (by decide)

end PaidCerts

/-! ## Transitive axiom audit -/

#print axioms PaidCerts.inS_B_j383473
#print axioms PaidCerts.inS_B0_j383473
#print axioms PaidCerts.residual11_j383473
#print axioms PaidCerts.q_paid_j383473
#print axioms PaidCerts.stepon_of_paid_j383473
#print axioms PaidCerts.discharged_fin_j383473
