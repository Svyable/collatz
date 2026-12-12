import Test4Check

/-! # T1 certificate (paid), j = 26096 (B = 120253546, B₀ = 11273770)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 3656 t=126,
`S(B₀)` ray 0 t=78289, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 26096` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j26096_ray_mem : ((637767, 497664, 1210762, 944784) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 3656) (by rfl)

theorem inS_B_j26096 : inS 120253546 = true := by
  have h : rayHits (637767, 497664, 1210762, 944784) 120253546 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨126, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j26096_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j26096_ray_mem : ((615, 576, 154, 144) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 0) (by rfl)

theorem inS_B0_j26096 : inS 11273770 = true := by
  have h : rayHits (615, 576, 154, 144) 11273770 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨78289, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j26096_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j26096 : Residual11 120253546 := by
  show test4 120253546 = false ∧ (120253546 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j26096 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 120253546) :
    Collatz.StepOnGlue.Q P 120253546 :=
  stepon_of_paid_admitted hp 26096
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j26096 residual11_j26096 inS_B0_j26096 below

end PaidCerts

#print axioms PaidCerts.q_paid_j26096
