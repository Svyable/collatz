import Test4Check

/-! # T1 certificate (paid), j = 60792 (B = 280132714, B₀ = 26262442)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 8774 t=332,
`S(B₀)` ray 0 t=182377, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 60792` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j60792_ray_mem : ((780123, 497664, 1316458, 839808) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 8774) (by rfl)

theorem inS_B_j60792 : inS 280132714 = true := by
  have h : rayHits (780123, 497664, 1316458, 839808) 280132714 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨332, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j60792_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j60792_ray_mem : ((615, 576, 154, 144) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 0) (by rfl)

theorem inS_B0_j60792 : inS 26262442 = true := by
  have h : rayHits (615, 576, 154, 144) 26262442 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨182377, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j60792_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j60792 : Residual11 280132714 := by
  show test4 280132714 = false ∧ (280132714 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j60792 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 280132714) :
    Collatz.StepOnGlue.Q P 280132714 :=
  stepon_of_paid_admitted hp 60792
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j60792 residual11_j60792 inS_B0_j60792 below

end PaidCerts

#print axioms PaidCerts.q_paid_j60792
