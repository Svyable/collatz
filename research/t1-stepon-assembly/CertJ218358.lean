import Test4Check

/-! # T1 certificate (paid), j = 218358 (B = 1006196842, B₀ = 94330954)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 122 t=3194,
`S(B₀)` ray 14683 t=34, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 218358` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j218358_ray_mem : ((83439, 82944, 316810, 314928) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 122) (by rfl)

theorem inS_B_j218358 : inS 1006196842 = true := by
  have h : rayHits (83439, 82944, 316810, 314928) 1006196842 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨3194, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j218358_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j218358_ray_mem : ((1532955, 995328, 4087882, 2654208) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 14683) (by rfl)

theorem inS_B0_j218358 : inS 94330954 = true := by
  have h : rayHits (1532955, 995328, 4087882, 2654208) 94330954 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨34, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j218358_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j218358 : Residual11 1006196842 := by
  show test4 1006196842 = false ∧ (1006196842 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j218358 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 1006196842) :
    Collatz.StepOnGlue.Q P 1006196842 :=
  stepon_of_paid_admitted hp 218358
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j218358 residual11_j218358 inS_B0_j218358 below

end PaidCerts

#print axioms PaidCerts.q_paid_j218358
