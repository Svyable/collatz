import Test4Check

/-! # T1 certificate (paid), j = 93889 (B = 432643690, B₀ = 40560346)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 743 t=2,
`S(B₀)` ray 0 t=281668, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 93889` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j93889_ray_mem : ((506907, 497664, 145989226, 143327232) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 743) (by rfl)

theorem inS_B_j93889 : inS 432643690 = true := by
  have h : rayHits (506907, 497664, 145989226, 143327232) 432643690 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨2, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j93889_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j93889_ray_mem : ((615, 576, 154, 144) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 0) (by rfl)

theorem inS_B0_j93889 : inS 40560346 = true := by
  have h : rayHits (615, 576, 154, 144) 40560346 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨281668, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j93889_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j93889 : Residual11 432643690 := by
  show test4 432643690 = false ∧ (432643690 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j93889 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 432643690) :
    Collatz.StepOnGlue.Q P 432643690 :=
  stepon_of_paid_admitted hp 93889
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j93889 residual11_j93889 inS_B0_j93889 below

end PaidCerts

#print axioms PaidCerts.q_paid_j93889
