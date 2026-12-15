import Test4Check

/-! # T1 certificate (paid), j = 233488 (B = 1075915882, B₀ = 100867114)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 1724 t=539,
`S(B₀)` ray 0 t=700465, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 233488` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j233488_ray_mem : ((738075, 497664, 2952298, 1990656) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 1724) (by rfl)

theorem inS_B_j233488 : inS 1075915882 = true := by
  have h : rayHits (738075, 497664, 2952298, 1990656) 1075915882 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨539, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j233488_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j233488_ray_mem : ((615, 576, 154, 144) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 0) (by rfl)

theorem inS_B0_j233488 : inS 100867114 = true := by
  have h : rayHits (615, 576, 154, 144) 100867114 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨700465, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j233488_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j233488 : Residual11 1075915882 := by
  show test4 1075915882 = false ∧ (1075915882 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j233488 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 1075915882) :
    Collatz.StepOnGlue.Q P 1075915882 :=
  stepon_of_paid_admitted hp 233488
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j233488 residual11_j233488 inS_B0_j233488 below

end PaidCerts

#print axioms PaidCerts.q_paid_j233488
