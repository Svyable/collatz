import Test4Check

/-! # T1 certificate (gate-free), j = 17587 (B = 81044074)

Regenerated with unique declaration names for the 49-case T1 assembly.
`S(B)` ray 4413 t=0; `Residual11 B` via the
reflected checker `test4_false_of`; gate-free `Covered 17587` by decide;
discharge via `stepon_of_gatefree` (Below is membership shape only). -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_g17587_ray_mem : ((500271, 497664, 81044074, 80621568) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 4413) (by rfl)

theorem inS_B_g17587 : inS 81044074 = true := by
  have h : rayHits (500271, 497664, 81044074, 80621568) 81044074 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨0, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_g17587_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_g17587 : Residual11 81044074 := by
  show test4 81044074 = false ∧ (81044074 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_gatefree_g17587 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 81044074) :
    Collatz.StepOnGlue.Q P 81044074 :=
  Collatz.StepOnGlue.stepon_of_gatefree (S := S)
    (Residual11 := Residual11) hp 17587
    (by unfold Collatz.PrincipiaGateFree.Covered; decide)
    inS_B_g17587 residual11_g17587 below

end PaidCerts

#print axioms PaidCerts.q_gatefree_g17587
