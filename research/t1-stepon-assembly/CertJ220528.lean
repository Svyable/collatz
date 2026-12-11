import Test4Check

/-! # T1 certificate (paid), j = 220528 (B = 1016196202, B₀ = 95268394)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 1724 t=509,
`S(B₀)` ray 10254 t=34, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 220528` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j220528_ray_mem : ((738075, 497664, 2952298, 1990656) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 1724) (by rfl)

theorem inS_B_j220528 : inS 1016196202 = true := by
  have h : rayHits (738075, 497664, 2952298, 1990656) 1016196202 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨509, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j220528_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j220528_ray_mem : ((942247, 497664, 5025322, 2654208) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 10254) (by rfl)

theorem inS_B0_j220528 : inS 95268394 = true := by
  have h : rayHits (942247, 497664, 5025322, 2654208) 95268394 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨34, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j220528_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j220528 : Residual11 1016196202 := by
  show test4 1016196202 = false ∧ (1016196202 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j220528 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 1016196202) :
    Collatz.StepOnGlue.Q P 1016196202 :=
  stepon_of_paid_admitted hp 220528
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j220528 residual11_j220528 inS_B0_j220528 below

end PaidCerts

#print axioms PaidCerts.q_paid_j220528
