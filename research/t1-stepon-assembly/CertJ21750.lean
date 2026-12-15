import Test4Check

/-! # T1 certificate (paid), j = 21750 (B = 100227178, B₀ = 9396298)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 8768 t=118,
`S(B₀)` ray 14683 t=2, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 21750` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j21750_ray_mem : ((669531, 497664, 1129834, 839808) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 8768) (by rfl)

theorem inS_B_j21750 : inS 100227178 = true := by
  have h : rayHits (669531, 497664, 1129834, 839808) 100227178 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨118, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j21750_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j21750_ray_mem : ((1532955, 995328, 4087882, 2654208) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 14683) (by rfl)

theorem inS_B0_j21750 : inS 9396298 = true := by
  have h : rayHits (1532955, 995328, 4087882, 2654208) 9396298 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨2, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j21750_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j21750 : Residual11 100227178 := by
  show test4 100227178 = false ∧ (100227178 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j21750 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 100227178) :
    Collatz.StepOnGlue.Q P 100227178 :=
  stepon_of_paid_admitted hp 21750
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j21750 residual11_j21750 inS_B0_j21750 below

end PaidCerts

#print axioms PaidCerts.q_paid_j21750
