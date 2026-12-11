import Test4Check

/-! # T1 certificate (paid), j = 31681 (B = 145989226, B₀ = 13686490)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 4461 t=0,
`S(B₀)` ray 1223 t=0, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 31681` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j31681_ray_mem : ((901167, 497664, 145989226, 80621568) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 4461) (by rfl)

theorem inS_B_j31681 : inS 145989226 = true := by
  have h : rayHits (901167, 497664, 145989226, 80621568) 145989226 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨0, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j31681_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j31681_ray_mem : ((962331, 497664, 13686490, 7077888) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 1223) (by rfl)

theorem inS_B0_j31681 : inS 13686490 = true := by
  have h : rayHits (962331, 497664, 13686490, 7077888) 13686490 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨0, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j31681_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j31681 : Residual11 145989226 := by
  show test4 145989226 = false ∧ (145989226 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j31681 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 145989226) :
    Collatz.StepOnGlue.Q P 145989226 :=
  stepon_of_paid_admitted hp 31681
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j31681 residual11_j31681 inS_B0_j31681 below

end PaidCerts

#print axioms PaidCerts.q_paid_j31681
