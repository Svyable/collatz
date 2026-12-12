import Test4Check

/-! # T1 certificate (paid), j = 120304 (B = 554364010, B₀ = 51971626)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 1724 t=277,
`S(B₀)` ray 0 t=360913, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 120304` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j120304_ray_mem : ((738075, 497664, 2952298, 1990656) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 1724) (by rfl)

theorem inS_B_j120304 : inS 554364010 = true := by
  have h : rayHits (738075, 497664, 2952298, 1990656) 554364010 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨277, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j120304_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j120304_ray_mem : ((615, 576, 154, 144) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 0) (by rfl)

theorem inS_B0_j120304 : inS 51971626 = true := by
  have h : rayHits (615, 576, 154, 144) 51971626 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨360913, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j120304_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j120304 : Residual11 554364010 := by
  show test4 554364010 = false ∧ (554364010 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j120304 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 554364010) :
    Collatz.StepOnGlue.Q P 554364010 :=
  stepon_of_paid_admitted hp 120304
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j120304 residual11_j120304 inS_B0_j120304 below

end PaidCerts

#print axioms PaidCerts.q_paid_j120304
