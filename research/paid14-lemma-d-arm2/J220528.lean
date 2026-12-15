import Test4Check

/-! # Paid discharge, j = 220528 (B = 1016196202, B₀ = 95268394)

One of the 47 paid certificates through the StepOn glue. Imports the
compiled machinery (`PaidMach.olean`); this file carries only this j's
certificates. `S(1016196202)` via ray 1724 at t=509
(source 254049051 survives); `S(95268394)` via ray
10254 at t=34 (source 17862823
survives); `Residual11(1016196202)` by reflected checker `test4_false_of` (see `Test4Check.lean`; sweep bound
`B / 196609 = 5168`) and Class11 false
(`k % 19683 = 10404`); `Covered 220528` (`220528 % 128 = 112`);
`T⁵(B) = B₀` is the uniform `meeting_five`. See `J2800.md` for the
build record. Standalone check (from this directory, machinery compiled):

  LEAN_PATH=. lean -DwarningAsError=true J220528.lean
-/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem ray1724_mem : ((738075, 497664, 2952298, 1990656) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 1724) (by rfl)

set_option maxRecDepth 100000 in
theorem ray10254_mem : ((942247, 497664, 5025322, 2654208) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 10254) (by rfl)

theorem inS_B_j220528 : inS 1016196202 = true := by
  have h : rayHits (738075, 497664, 2952298, 1990656) 1016196202 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨509, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, ray1724_mem, h⟩

theorem inS_B0_j220528 : inS 95268394 = true := by
  have h : rayHits (942247, 497664, 5025322, 2654208) 95268394 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨34, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, ray10254_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j220528 : Residual11 1016196202 := by
  show test4 1016196202 = false ∧ (1016196202 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

/-- **Discharge, j = 220528.** `Q P 1016196202` from shortcut-invariance of `P`
and `Below` at `1016196202` — no `hq` hypothesis: the `q_of_sparse_below` use
is discharged for this instance by `stepon_of_paid_admitted`. -/
theorem q_paid_j220528 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 1016196202) :
    Collatz.StepOnGlue.Q P 1016196202 :=
  stepon_of_paid_admitted hp 220528
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j220528 residual11_j220528 inS_B0_j220528 below

/-- Same discharge as a direct application of `stepon_of_paid` as written,
with its `hq` hypothesis carried explicitly. -/
theorem stepon_of_paid_j220528 {P : ℕ → Prop}
    (hq : ∀ {P : ℕ → Prop} {B c : ℕ},
      S B → S c → c < B →
        Collatz.StepOnGlue.TriplingAgreementBelowWith
          (Collatz.StepOnGlue.V S) P B → (P c ↔ P (9 * c - 1)))
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 1016196202) :
    Collatz.StepOnGlue.Q P 1016196202 :=
  Collatz.StepOnGlue.stepon_of_paid (S := S) (Residual11 := Residual11)
    hq hp 220528 (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j220528 residual11_j220528 inS_B0_j220528 below

/-- `B = 1016196202` is in the finite discharged set. -/
theorem discharged_fin_j220528 : Collatz.StepOnGlue.DischargedFin 1016196202 := by
  show 1016196202 ∈ Collatz.StepOnGlue.Paid47 ∨
    1016196202 ∈ Collatz.StepOnGlue.GateFree2
  exact Or.inl (by decide)

end PaidCerts

/-! ## Transitive axiom audit -/

#print axioms PaidCerts.inS_B_j220528
#print axioms PaidCerts.inS_B0_j220528
#print axioms PaidCerts.residual11_j220528
#print axioms PaidCerts.q_paid_j220528
#print axioms PaidCerts.stepon_of_paid_j220528
#print axioms PaidCerts.discharged_fin_j220528
