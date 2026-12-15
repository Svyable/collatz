import Test4Check

/-! # T1 certificate (paid), j = 32769 (B = 151002730, B₀ = 14156506)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 488 t=118,
`S(B₀)` ray 0 t=98308, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 32769` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j32769_ray_mem : ((931047, 497664, 2356714, 1259712) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 488) (by rfl)

theorem inS_B_j32769 : inS 151002730 = true := by
  have h : rayHits (931047, 497664, 2356714, 1259712) 151002730 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨118, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j32769_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j32769_ray_mem : ((615, 576, 154, 144) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 0) (by rfl)

theorem inS_B0_j32769 : inS 14156506 = true := by
  have h : rayHits (615, 576, 154, 144) 14156506 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨98308, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j32769_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j32769 : Residual11 151002730 := by
  show test4 151002730 = false ∧ (151002730 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j32769 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 151002730) :
    Collatz.StepOnGlue.Q P 151002730 :=
  stepon_of_paid_admitted hp 32769
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j32769 residual11_j32769 inS_B0_j32769 below

end PaidCerts

#print axioms PaidCerts.q_paid_j32769
