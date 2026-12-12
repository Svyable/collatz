import Test4Check

/-! # T1 certificate (paid), j = 217072 (B = 1000270954, B₀ = 93775402)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 1724 t=501,
`S(B₀)` ray 0 t=651217, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 217072` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j217072_ray_mem : ((738075, 497664, 2952298, 1990656) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 1724) (by rfl)

theorem inS_B_j217072 : inS 1000270954 = true := by
  have h : rayHits (738075, 497664, 2952298, 1990656) 1000270954 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨501, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j217072_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j217072_ray_mem : ((615, 576, 154, 144) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 0) (by rfl)

theorem inS_B0_j217072 : inS 93775402 = true := by
  have h : rayHits (615, 576, 154, 144) 93775402 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨651217, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j217072_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j217072 : Residual11 1000270954 := by
  show test4 1000270954 = false ∧ (1000270954 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j217072 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 1000270954) :
    Collatz.StepOnGlue.Q P 1000270954 :=
  stepon_of_paid_admitted hp 217072
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j217072 residual11_j217072 inS_B0_j217072 below

end PaidCerts

#print axioms PaidCerts.q_paid_j217072
