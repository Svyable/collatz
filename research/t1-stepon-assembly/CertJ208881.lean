import Test4Check

/-! # T1 certificate (paid), j = 208881 (B = 962526826, B₀ = 90236890)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 126 t=3055,
`S(B₀)` ray 0 t=626644, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 208881` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j208881_ray_mem : ((111087, 82944, 421786, 314928) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 126) (by rfl)

theorem inS_B_j208881 : inS 962526826 = true := by
  have h : rayHits (111087, 82944, 421786, 314928) 962526826 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨3055, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j208881_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j208881_ray_mem : ((615, 576, 154, 144) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 0) (by rfl)

theorem inS_B0_j208881 : inS 90236890 = true := by
  have h : rayHits (615, 576, 154, 144) 90236890 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨626644, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j208881_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j208881 : Residual11 962526826 := by
  show test4 962526826 = false ∧ (962526826 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j208881 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 962526826) :
    Collatz.StepOnGlue.Q P 962526826 :=
  stepon_of_paid_admitted hp 208881
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j208881 residual11_j208881 inS_B0_j208881 below

end PaidCerts

#print axioms PaidCerts.q_paid_j208881
