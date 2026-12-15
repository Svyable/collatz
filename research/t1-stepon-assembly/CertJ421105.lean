import Test4Check

/-! # T1 certificate (paid), j = 421105 (B = 1940455018, B₀ = 181917658)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 2720 t=35,
`S(B₀)` ray 0 t=1263316, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 421105` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j421105_ray_mem : ((548935, 497664, 59285098, 53747712) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 2720) (by rfl)

theorem inS_B_j421105 : inS 1940455018 = true := by
  have h : rayHits (548935, 497664, 59285098, 53747712) 1940455018 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨35, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j421105_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j421105_ray_mem : ((615, 576, 154, 144) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 0) (by rfl)

theorem inS_B0_j421105 : inS 181917658 = true := by
  have h : rayHits (615, 576, 154, 144) 181917658 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨1263316, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j421105_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j421105 : Residual11 1940455018 := by
  show test4 1940455018 = false ∧ (1940455018 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j421105 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 1940455018) :
    Collatz.StepOnGlue.Q P 1940455018 :=
  stepon_of_paid_admitted hp 421105
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j421105 residual11_j421105 inS_B0_j421105 below

end PaidCerts

#print axioms PaidCerts.q_paid_j421105
