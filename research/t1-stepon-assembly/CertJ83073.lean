import Test4Check

/-! # T1 certificate (paid), j = 83073 (B = 382803562, B₀ = 35887834)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 10405 t=36,
`S(B₀)` ray 0 t=249220, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 83073` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j83073_ray_mem : ((987975, 497664, 20006506, 10077696) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 10405) (by rfl)

theorem inS_B_j83073 : inS 382803562 = true := by
  have h : rayHits (987975, 497664, 20006506, 10077696) 382803562 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨36, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j83073_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j83073_ray_mem : ((615, 576, 154, 144) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 0) (by rfl)

theorem inS_B0_j83073 : inS 35887834 = true := by
  have h : rayHits (615, 576, 154, 144) 35887834 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨249220, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j83073_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j83073 : Residual11 382803562 := by
  show test4 382803562 = false ∧ (382803562 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j83073 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 382803562) :
    Collatz.StepOnGlue.Q P 382803562 :=
  stepon_of_paid_admitted hp 83073
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j83073 residual11_j83073 inS_B0_j83073 below

end PaidCerts

#print axioms PaidCerts.q_paid_j83073
