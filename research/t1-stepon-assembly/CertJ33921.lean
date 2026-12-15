import Test4Check

/-! # T1 certificate (paid), j = 33921 (B = 156311146, B₀ = 14654170)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 126 t=495,
`S(B₀)` ray 0 t=101764, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 33921` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j33921_ray_mem : ((111087, 82944, 421786, 314928) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 126) (by rfl)

theorem inS_B_j33921 : inS 156311146 = true := by
  have h : rayHits (111087, 82944, 421786, 314928) 156311146 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨495, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j33921_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j33921_ray_mem : ((615, 576, 154, 144) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 0) (by rfl)

theorem inS_B0_j33921 : inS 14654170 = true := by
  have h : rayHits (615, 576, 154, 144) 14654170 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨101764, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j33921_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j33921 : Residual11 156311146 := by
  show test4 156311146 = false ∧ (156311146 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j33921 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 156311146) :
    Collatz.StepOnGlue.Q P 156311146 :=
  stepon_of_paid_admitted hp 33921
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j33921 residual11_j33921 inS_B0_j33921 below

end PaidCerts

#print axioms PaidCerts.q_paid_j33921
