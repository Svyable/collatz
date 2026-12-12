import Test4Check

/-! # T1 certificate (paid), j = 47529 (B = 219016810, B₀ = 20532826)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 136 t=694,
`S(B₀)` ray 0 t=142588, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 47529` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j47529_ray_mem : ((120303, 82944, 456778, 314928) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 136) (by rfl)

theorem inS_B_j47529 : inS 219016810 = true := by
  have h : rayHits (120303, 82944, 456778, 314928) 219016810 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨694, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j47529_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j47529_ray_mem : ((615, 576, 154, 144) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 0) (by rfl)

theorem inS_B0_j47529 : inS 20532826 = true := by
  have h : rayHits (615, 576, 154, 144) 20532826 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨142588, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j47529_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j47529 : Residual11 219016810 := by
  show test4 219016810 = false ∧ (219016810 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j47529 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 219016810) :
    Collatz.StepOnGlue.Q P 219016810 :=
  stepon_of_paid_admitted hp 47529
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j47529 residual11_j47529 inS_B0_j47529 below

end PaidCerts

#print axioms PaidCerts.q_paid_j47529
