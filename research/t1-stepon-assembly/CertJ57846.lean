import Test4Check

/-! # T1 certificate (paid), j = 57846 (B = 266557546, B₀ = 24989770)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 9201 t=316,
`S(B₀)` ray 513 t=9, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 57846` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j57846_ray_mem : ((698203, 497664, 1178218, 839808) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 9201) (by rfl)

theorem inS_B_j57846 : inS 266557546 = true := by
  have h : rayHits (698203, 497664, 1178218, 839808) 266557546 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨316, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j57846_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j57846_ray_mem : ((792303, 497664, 3756106, 2359296) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 513) (by rfl)

theorem inS_B0_j57846 : inS 24989770 = true := by
  have h : rayHits (792303, 497664, 3756106, 2359296) 24989770 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨9, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j57846_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j57846 : Residual11 266557546 := by
  show test4 266557546 = false ∧ (266557546 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j57846 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 266557546) :
    Collatz.StepOnGlue.Q P 266557546 :=
  stepon_of_paid_admitted hp 57846
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j57846 residual11_j57846 inS_B0_j57846 below

end PaidCerts

#print axioms PaidCerts.q_paid_j57846
