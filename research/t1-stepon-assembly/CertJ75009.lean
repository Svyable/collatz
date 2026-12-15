import Test4Check

/-! # T1 certificate (paid), j = 75009 (B = 345644650, B₀ = 32404186)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 8537 t=364,
`S(B₀)` ray 562 t=218, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 75009` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j75009_ray_mem : ((918267, 497664, 1743274, 944784) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 8537) (by rfl)

theorem inS_B_j75009 : inS 345644650 = true := by
  have h : rayHits (918267, 497664, 1743274, 944784) 345644650 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨364, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j75009_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j75009_ray_mem : ((873375, 497664, 258778, 147456) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 562) (by rfl)

theorem inS_B0_j75009 : inS 32404186 = true := by
  have h : rayHits (873375, 497664, 258778, 147456) 32404186 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨218, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j75009_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j75009 : Residual11 345644650 := by
  show test4 345644650 = false ∧ (345644650 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j75009 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 345644650) :
    Collatz.StepOnGlue.Q P 345644650 :=
  stepon_of_paid_admitted hp 75009
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j75009 residual11_j75009 inS_B0_j75009 below

end PaidCerts

#print axioms PaidCerts.q_paid_j75009
