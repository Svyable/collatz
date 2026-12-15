import Test4Check

/-! # T1 certificate (paid), j = 101889 (B = 469507690, B₀ = 44016346)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 4 t=13416,
`S(B₀)` ray 0 t=305668, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 101889` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j101889_ray_mem : ((21735, 13824, 55018, 34992) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 4) (by rfl)

theorem inS_B_j101889 : inS 469507690 = true := by
  have h : rayHits (21735, 13824, 55018, 34992) 469507690 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨13416, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j101889_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j101889_ray_mem : ((615, 576, 154, 144) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 0) (by rfl)

theorem inS_B0_j101889 : inS 44016346 = true := by
  have h : rayHits (615, 576, 154, 144) 44016346 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨305668, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j101889_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j101889 : Residual11 469507690 := by
  show test4 469507690 = false ∧ (469507690 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j101889 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 469507690) :
    Collatz.StepOnGlue.Q P 469507690 :=
  stepon_of_paid_admitted hp 101889
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j101889 residual11_j101889 inS_B0_j101889 below

end PaidCerts

#print axioms PaidCerts.q_paid_j101889
