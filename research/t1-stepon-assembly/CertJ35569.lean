import Test4Check

/-! # T1 certificate (paid), j = 35569 (B = 163905130, B₀ = 15366106)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 4427 t=1,
`S(B₀)` ray 0 t=106708, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 35569` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j35569_ray_mem : ((514095, 497664, 83283562, 80621568) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 4427) (by rfl)

theorem inS_B_j35569 : inS 163905130 = true := by
  have h : rayHits (514095, 497664, 83283562, 80621568) 163905130 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨1, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j35569_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j35569_ray_mem : ((615, 576, 154, 144) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 0) (by rfl)

theorem inS_B0_j35569 : inS 15366106 = true := by
  have h : rayHits (615, 576, 154, 144) 15366106 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨106708, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j35569_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j35569 : Residual11 163905130 := by
  show test4 163905130 = false ∧ (163905130 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j35569 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 163905130) :
    Collatz.StepOnGlue.Q P 163905130 :=
  stepon_of_paid_admitted hp 35569
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j35569 residual11_j35569 inS_B0_j35569 below

end PaidCerts

#print axioms PaidCerts.q_paid_j35569
