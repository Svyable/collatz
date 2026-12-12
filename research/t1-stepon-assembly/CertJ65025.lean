import Test4Check

/-! # T1 certificate (paid), j = 65025 (B = 299638378, B₀ = 28091098)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 136 t=950,
`S(B₀)` ray 9168 t=6, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 65025` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j65025_ray_mem : ((120303, 82944, 456778, 314928) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 136) (by rfl)

theorem inS_B_j65025 : inS 299638378 = true := by
  have h : rayHits (120303, 82944, 456778, 314928) 299638378 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨950, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j65025_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j65025_ray_mem : ((525403, 497664, 4203226, 3981312) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 9168) (by rfl)

theorem inS_B0_j65025 : inS 28091098 = true := by
  have h : rayHits (525403, 497664, 4203226, 3981312) 28091098 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨6, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j65025_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j65025 : Residual11 299638378 := by
  show test4 299638378 = false ∧ (299638378 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j65025 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 299638378) :
    Collatz.StepOnGlue.Q P 299638378 :=
  stepon_of_paid_admitted hp 65025
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j65025 residual11_j65025 inS_B0_j65025 below

end PaidCerts

#print axioms PaidCerts.q_paid_j65025
