import PaidMach

/-! # Gate-free discharge, j = 24391 (B = 112396906)

One of the two gate-free certificates through the StepOn glue.
Imports the compiled machinery (`PaidMach.olean`, which imports
`PaidGlue.olean`); this file carries only this j's certificates.
`B = 10 + 144 * (22 + 32 * 24391) = 112396906`; gate-free `Covered 24391`
(24391 % 8192 = 8007); `S(112396906)` via ray 4447 at t=0 (source 693807 survives);
`Residual11(112396906)` by `test4 = false` (sweep bound
`B / 196609 = 571`) and Class11 false
(`k % 19683 = 12897`). Discharge via `stepon_of_gatefree`
(no `Below` use in the proof; `below` is membership-shape only).
Standalone check (machinery compiled, from the directory holding
`PaidGlue.olean`/`PaidMach.olean`):

  LEAN_PATH=. lean -DwarningAsError=true G24391.lean
-/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem ray4447_mem : ((693807, 497664, 112396906, 80621568) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 4447) (by rfl)

theorem inS_B_g24391 : inS 112396906 = true := by
  have h : rayHits (693807, 497664, 112396906, 80621568) 112396906 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨0, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, ray4447_mem, h⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem residual11_g24391 : Residual11 112396906 := by
  show test4 112396906 = false ∧ (112396906 - 10) / 144 % 19683 ≠ 12374
  refine ⟨by decide, by decide⟩

/-- **Gate-free discharge, j = 24391.** `Q P 112396906` from
shortcut-invariance of `P` (and `Below` as membership shape;
`stepon_of_gatefree` does not use it). -/
theorem q_gatefree_g24391 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 112396906) :
    Collatz.StepOnGlue.Q P 112396906 := by
  have h := Collatz.StepOnGlue.stepon_of_gatefree (S := S)
    (Residual11 := Residual11) hp 24391
    (by unfold Collatz.PrincipiaGateFree.Covered; decide)
    inS_B_g24391 residual11_g24391 below
  exact h

/-- `B = 112396906` is in the finite discharged set (gate-free side). -/
theorem discharged_fin_g24391 : Collatz.StepOnGlue.DischargedFin 112396906 := by
  show 112396906 ∈ Collatz.StepOnGlue.Paid47 ∨
    112396906 ∈ Collatz.StepOnGlue.GateFree2
  exact Or.inr (by decide)

end PaidCerts

/-! ## Transitive axiom audit -/

#print axioms PaidCerts.inS_B_g24391
#print axioms PaidCerts.residual11_g24391
#print axioms PaidCerts.q_gatefree_g24391
#print axioms PaidCerts.discharged_fin_g24391
