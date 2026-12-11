import Test4Check

/-! # T1 certificate (paid), j = 50752 (B = 233868394, B₀ = 21925162)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 1724 t=116,
`S(B₀)` ray 0 t=152257, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 50752` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j50752_ray_mem : ((738075, 497664, 2952298, 1990656) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 1724) (by rfl)

theorem inS_B_j50752 : inS 233868394 = true := by
  have h : rayHits (738075, 497664, 2952298, 1990656) 233868394 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨116, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j50752_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j50752_ray_mem : ((615, 576, 154, 144) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 0) (by rfl)

theorem inS_B0_j50752 : inS 21925162 = true := by
  have h : rayHits (615, 576, 154, 144) 21925162 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨152257, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j50752_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j50752 : Residual11 233868394 := by
  show test4 233868394 = false ∧ (233868394 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j50752 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 233868394) :
    Collatz.StepOnGlue.Q P 233868394 :=
  stepon_of_paid_admitted hp 50752
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j50752 residual11_j50752 inS_B0_j50752 below

end PaidCerts

#print axioms PaidCerts.q_paid_j50752
