import Test4Check

/-! # T1 certificate (paid), j = 310518 (B = 1430870122, B₀ = 134144074)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 488 t=1134,
`S(B₀)` ray 14683 t=49, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 310518` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j310518_ray_mem : ((931047, 497664, 2356714, 1259712) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 488) (by rfl)

theorem inS_B_j310518 : inS 1430870122 = true := by
  have h : rayHits (931047, 497664, 2356714, 1259712) 1430870122 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨1134, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j310518_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j310518_ray_mem : ((1532955, 995328, 4087882, 2654208) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 14683) (by rfl)

theorem inS_B0_j310518 : inS 134144074 = true := by
  have h : rayHits (1532955, 995328, 4087882, 2654208) 134144074 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨49, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j310518_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j310518 : Residual11 1430870122 := by
  show test4 1430870122 = false ∧ (1430870122 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j310518 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 1430870122) :
    Collatz.StepOnGlue.Q P 1430870122 :=
  stepon_of_paid_admitted hp 310518
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j310518 residual11_j310518 inS_B0_j310518 below

end PaidCerts

#print axioms PaidCerts.q_paid_j310518
