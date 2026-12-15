import Test4Check

/-! # T1 certificate (paid), j = 78400 (B = 361270378, B₀ = 33869098)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 1724 t=180,
`S(B₀)` ray 0 t=235201, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 78400` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j78400_ray_mem : ((738075, 497664, 2952298, 1990656) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 1724) (by rfl)

theorem inS_B_j78400 : inS 361270378 = true := by
  have h : rayHits (738075, 497664, 2952298, 1990656) 361270378 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨180, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j78400_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j78400_ray_mem : ((615, 576, 154, 144) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 0) (by rfl)

theorem inS_B0_j78400 : inS 33869098 = true := by
  have h : rayHits (615, 576, 154, 144) 33869098 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨235201, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j78400_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j78400 : Residual11 361270378 := by
  show test4 361270378 = false ∧ (361270378 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j78400 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 361270378) :
    Collatz.StepOnGlue.Q P 361270378 :=
  stepon_of_paid_admitted hp 78400
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j78400 residual11_j78400 inS_B0_j78400 below

end PaidCerts

#print axioms PaidCerts.q_paid_j78400
