import Test4Check

/-! # T1 certificate (paid), j = 383473 (B = 1767046762, B₀ = 165660634)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 7871 t=20,
`S(B₀)` ray 0 t=1150420, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 383473` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j383473_ray_mem : ((954415, 497664, 154615402, 80621568) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 7871) (by rfl)

theorem inS_B_j383473 : inS 1767046762 = true := by
  have h : rayHits (954415, 497664, 154615402, 80621568) 1767046762 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨20, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j383473_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j383473_ray_mem : ((615, 576, 154, 144) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 0) (by rfl)

theorem inS_B0_j383473 : inS 165660634 = true := by
  have h : rayHits (615, 576, 154, 144) 165660634 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨1150420, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j383473_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j383473 : Residual11 1767046762 := by
  show test4 1767046762 = false ∧ (1767046762 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j383473 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 1767046762) :
    Collatz.StepOnGlue.Q P 1767046762 :=
  stepon_of_paid_admitted hp 383473
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j383473 residual11_j383473 inS_B0_j383473 below

end PaidCerts

#print axioms PaidCerts.q_paid_j383473
