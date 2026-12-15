import PaidMach

/-! # Gate-free discharge, j = 17587 (B = 81044074)

One of the two gate-free certificates through the StepOn glue.
Imports the compiled machinery (`PaidMach.olean`, which imports
`PaidGlue.olean`); this file carries only this j's certificates.
`B = 10 + 144 * (22 + 32 * 17587) = 81044074`; gate-free `Covered 17587`
(17587 % 2048 = 1203); `S(81044074)` via ray 4413 at t=0 (source 500271 survives);
`Residual11(81044074)` by `test4 = false` (sweep bound
`B / 196609 = 412`) and Class11 false
(`k % 19683 = 11682`). Discharge via `stepon_of_gatefree`
(no `Below` use in the proof; `below` is membership-shape only).
Standalone check (machinery compiled, from the directory holding
`PaidGlue.olean`/`PaidMach.olean`):

  LEAN_PATH=. lean -DwarningAsError=true G17587.lean
-/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem ray4413_mem : ((500271, 497664, 81044074, 80621568) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 4413) (by rfl)

theorem inS_B_g17587 : inS 81044074 = true := by
  have h : rayHits (500271, 497664, 81044074, 80621568) 81044074 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨0, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, ray4413_mem, h⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem residual11_g17587 : Residual11 81044074 := by
  show test4 81044074 = false ∧ (81044074 - 10) / 144 % 19683 ≠ 12374
  refine ⟨by decide, by decide⟩

/-- **Gate-free discharge, j = 17587.** `Q P 81044074` from
shortcut-invariance of `P` (and `Below` as membership shape;
`stepon_of_gatefree` does not use it). -/
theorem q_gatefree_g17587 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 81044074) :
    Collatz.StepOnGlue.Q P 81044074 := by
  have h := Collatz.StepOnGlue.stepon_of_gatefree (S := S)
    (Residual11 := Residual11) hp 17587
    (by unfold Collatz.PrincipiaGateFree.Covered; decide)
    inS_B_g17587 residual11_g17587 below
  exact h

/-- `B = 81044074` is in the finite discharged set (gate-free side). -/
theorem discharged_fin_g17587 : Collatz.StepOnGlue.DischargedFin 81044074 := by
  show 81044074 ∈ Collatz.StepOnGlue.Paid47 ∨
    81044074 ∈ Collatz.StepOnGlue.GateFree2
  exact Or.inr (by decide)

end PaidCerts

/-! ## Transitive axiom audit -/

#print axioms PaidCerts.inS_B_g17587
#print axioms PaidCerts.residual11_g17587
#print axioms PaidCerts.q_gatefree_g17587
#print axioms PaidCerts.discharged_fin_g17587
