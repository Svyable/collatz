import Test4Check

/-! # T1 certificate (paid), j = 26992 (B = 124382314, B₀ = 11660842)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 1724 t=61,
`S(B₀)` ray 13572 t=16, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 26992` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j26992_ray_mem : ((738075, 497664, 2952298, 1990656) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 1724) (by rfl)

theorem inS_B_j26992 : inS 124382314 = true := by
  have h : rayHits (738075, 497664, 2952298, 1990656) 124382314 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨61, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j26992_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j26992_ray_mem : ((783007, 497664, 1044010, 663552) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 13572) (by rfl)

theorem inS_B0_j26992 : inS 11660842 = true := by
  have h : rayHits (783007, 497664, 1044010, 663552) 11660842 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨16, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j26992_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j26992 : Residual11 124382314 := by
  show test4 124382314 = false ∧ (124382314 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j26992 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 124382314) :
    Collatz.StepOnGlue.Q P 124382314 :=
  stepon_of_paid_admitted hp 26992
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j26992 residual11_j26992 inS_B0_j26992 below

end PaidCerts

#print axioms PaidCerts.q_paid_j26992
