import Test4Check

/-! # T1 certificate (paid), j = 29061 (B = 133916266, B₀ = 12554650)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 128 t=424,
`S(B₀)` ray 0 t=87184, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 29061` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j29061_ray_mem : ((101871, 82944, 386794, 314928) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 128) (by rfl)

theorem inS_B_j29061 : inS 133916266 = true := by
  have h : rayHits (101871, 82944, 386794, 314928) 133916266 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨424, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j29061_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j29061_ray_mem : ((615, 576, 154, 144) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 0) (by rfl)

theorem inS_B0_j29061 : inS 12554650 = true := by
  have h : rayHits (615, 576, 154, 144) 12554650 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨87184, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j29061_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j29061 : Residual11 133916266 := by
  show test4 133916266 = false ∧ (133916266 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j29061 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 133916266) :
    Collatz.StepOnGlue.Q P 133916266 :=
  stepon_of_paid_admitted hp 29061
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j29061 residual11_j29061 inS_B0_j29061 below

end PaidCerts

#print axioms PaidCerts.q_paid_j29061
