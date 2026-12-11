import Test4Check

/-! # T1 certificate (paid), j = 106992 (B = 493022314, B₀ = 46220842)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 4 t=14088,
`S(B₀)` ray 0 t=320977, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 106992` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j106992_ray_mem : ((21735, 13824, 55018, 34992) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 4) (by rfl)

theorem inS_B_j106992 : inS 493022314 = true := by
  have h : rayHits (21735, 13824, 55018, 34992) 493022314 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨14088, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j106992_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j106992_ray_mem : ((615, 576, 154, 144) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 0) (by rfl)

theorem inS_B0_j106992 : inS 46220842 = true := by
  have h : rayHits (615, 576, 154, 144) 46220842 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨320977, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j106992_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j106992 : Residual11 493022314 := by
  show test4 493022314 = false ∧ (493022314 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j106992 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 493022314) :
    Collatz.StepOnGlue.Q P 493022314 :=
  stepon_of_paid_admitted hp 106992
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j106992 residual11_j106992 inS_B0_j106992 below

end PaidCerts

#print axioms PaidCerts.q_paid_j106992
