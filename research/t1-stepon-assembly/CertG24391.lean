import Test4Check

/-! # T1 certificate (gate-free), j = 24391 (B = 112396906)

Regenerated with unique declaration names for the 49-case T1 assembly.
`S(B)` ray 4447 t=0; `Residual11 B` via the
reflected checker `test4_false_of`; gate-free `Covered 24391` by decide;
discharge via `stepon_of_gatefree` (Below is membership shape only). -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_g24391_ray_mem : ((693807, 497664, 112396906, 80621568) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 4447) (by rfl)

theorem inS_B_g24391 : inS 112396906 = true := by
  have h : rayHits (693807, 497664, 112396906, 80621568) 112396906 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨0, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_g24391_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_g24391 : Residual11 112396906 := by
  show test4 112396906 = false ∧ (112396906 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_gatefree_g24391 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 112396906) :
    Collatz.StepOnGlue.Q P 112396906 :=
  Collatz.StepOnGlue.stepon_of_gatefree (S := S)
    (Residual11 := Residual11) hp 24391
    (by unfold Collatz.PrincipiaGateFree.Covered; decide)
    inS_B_g24391 residual11_g24391 below

end PaidCerts

#print axioms PaidCerts.q_gatefree_g24391
