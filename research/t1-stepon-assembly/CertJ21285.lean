import Test4Check

/-! # T1 certificate (paid), j = 21285 (B = 98084458, B₀ = 9195418)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 136 t=310,
`S(B₀)` ray 0 t=63856, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 21285` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j21285_ray_mem : ((120303, 82944, 456778, 314928) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 136) (by rfl)

theorem inS_B_j21285 : inS 98084458 = true := by
  have h : rayHits (120303, 82944, 456778, 314928) 98084458 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨310, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j21285_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j21285_ray_mem : ((615, 576, 154, 144) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 0) (by rfl)

theorem inS_B0_j21285 : inS 9195418 = true := by
  have h : rayHits (615, 576, 154, 144) 9195418 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨63856, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j21285_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j21285 : Residual11 98084458 := by
  show test4 98084458 = false ∧ (98084458 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j21285 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 98084458) :
    Collatz.StepOnGlue.Q P 98084458 :=
  stepon_of_paid_admitted hp 21285
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j21285 residual11_j21285 inS_B0_j21285 below

end PaidCerts

#print axioms PaidCerts.q_paid_j21285
