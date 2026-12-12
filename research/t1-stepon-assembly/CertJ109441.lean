import Test4Check

/-! # T1 certificate (paid), j = 109441 (B = 504307306, B₀ = 47278810)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 755 t=2,
`S(B₀)` ray 0 t=328324, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 109441` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j109441_ray_mem : ((755739, 497664, 217652842, 143327232) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 755) (by rfl)

theorem inS_B_j109441 : inS 504307306 = true := by
  have h : rayHits (755739, 497664, 217652842, 143327232) 504307306 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨2, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j109441_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j109441_ray_mem : ((615, 576, 154, 144) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 0) (by rfl)

theorem inS_B0_j109441 : inS 47278810 = true := by
  have h : rayHits (615, 576, 154, 144) 47278810 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨328324, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j109441_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j109441 : Residual11 504307306 := by
  show test4 504307306 = false ∧ (504307306 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j109441 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 504307306) :
    Collatz.StepOnGlue.Q P 504307306 :=
  stepon_of_paid_admitted hp 109441
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j109441 residual11_j109441 inS_B0_j109441 below

end PaidCerts

#print axioms PaidCerts.q_paid_j109441
