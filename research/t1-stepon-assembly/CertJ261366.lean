import Test4Check

/-! # T1 certificate (paid), j = 261366 (B = 1204377706, B₀ = 112910410)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 361 t=1433,
`S(B₀)` ray 12233 t=5, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 261366` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j261366_ray_mem : ((552795, 497664, 932842, 839808) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 361) (by rfl)

theorem inS_B_j261366 : inS 1204377706 = true := by
  have h : rayHits (552795, 497664, 932842, 839808) 1204377706 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨1433, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j261366_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j261366_ray_mem : ((815871, 497664, 27879850, 17006112) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 12233) (by rfl)

theorem inS_B0_j261366 : inS 112910410 = true := by
  have h : rayHits (815871, 497664, 27879850, 17006112) 112910410 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨5, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j261366_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j261366 : Residual11 1204377706 := by
  show test4 1204377706 = false ∧ (1204377706 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j261366 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 1204377706) :
    Collatz.StepOnGlue.Q P 1204377706 :=
  stepon_of_paid_admitted hp 261366
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j261366 residual11_j261366 inS_B0_j261366 below

end PaidCerts

#print axioms PaidCerts.q_paid_j261366
