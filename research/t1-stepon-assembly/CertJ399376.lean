import Test4Check

/-! # T1 certificate (paid), j = 399376 (B = 1840327786, B₀ = 172530730)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 1724 t=923,
`S(B₀)` ray 0 t=1198129, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 399376` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j399376_ray_mem : ((738075, 497664, 2952298, 1990656) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 1724) (by rfl)

theorem inS_B_j399376 : inS 1840327786 = true := by
  have h : rayHits (738075, 497664, 2952298, 1990656) 1840327786 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨923, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j399376_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j399376_ray_mem : ((615, 576, 154, 144) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 0) (by rfl)

theorem inS_B0_j399376 : inS 172530730 = true := by
  have h : rayHits (615, 576, 154, 144) 172530730 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨1198129, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j399376_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j399376 : Residual11 1840327786 := by
  show test4 1840327786 = false ∧ (1840327786 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j399376 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 1840327786) :
    Collatz.StepOnGlue.Q P 1840327786 :=
  stepon_of_paid_admitted hp 399376
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j399376 residual11_j399376 inS_B0_j399376 below

end PaidCerts

#print axioms PaidCerts.q_paid_j399376
