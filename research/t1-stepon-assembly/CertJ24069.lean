import Test4Check

/-! # T1 certificate (paid), j = 24069 (B = 110913130, B₀ = 10398106)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 9198 t=131,
`S(B₀)` ray 0 t=72208, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 24069` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j24069_ray_mem : ((532315, 497664, 898282, 839808) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 9198) (by rfl)

theorem inS_B_j24069 : inS 110913130 = true := by
  have h : rayHits (532315, 497664, 898282, 839808) 110913130 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨131, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j24069_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j24069_ray_mem : ((615, 576, 154, 144) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 0) (by rfl)

theorem inS_B0_j24069 : inS 10398106 = true := by
  have h : rayHits (615, 576, 154, 144) 10398106 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨72208, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j24069_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j24069 : Residual11 110913130 := by
  show test4 110913130 = false ∧ (110913130 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j24069 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 110913130) :
    Collatz.StepOnGlue.Q P 110913130 :=
  stepon_of_paid_admitted hp 24069
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j24069 residual11_j24069 inS_B0_j24069 below

end PaidCerts

#print axioms PaidCerts.q_paid_j24069
