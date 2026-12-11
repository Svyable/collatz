import Test4Check

/-! # T1 certificate (paid), j = 155664 (B = 717302890, B₀ = 67247146)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 124 t=2276,
`S(B₀)` ray 0 t=466993, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 155664` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j155664_ray_mem : ((138735, 82944, 526762, 314928) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 124) (by rfl)

theorem inS_B_j155664 : inS 717302890 = true := by
  have h : rayHits (138735, 82944, 526762, 314928) 717302890 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨2276, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j155664_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j155664_ray_mem : ((615, 576, 154, 144) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 0) (by rfl)

theorem inS_B0_j155664 : inS 67247146 = true := by
  have h : rayHits (615, 576, 154, 144) 67247146 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨466993, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j155664_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j155664 : Residual11 717302890 := by
  show test4 717302890 = false ∧ (717302890 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j155664 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 717302890) :
    Collatz.StepOnGlue.Q P 717302890 :=
  stepon_of_paid_admitted hp 155664
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j155664 residual11_j155664 inS_B0_j155664 below

end PaidCerts

#print axioms PaidCerts.q_paid_j155664
