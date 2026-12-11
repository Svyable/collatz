import Test4Check

/-! # T1 certificate (paid), j = 54273 (B = 250093162, B₀ = 23446234)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 9087 t=263,
`S(B₀)` ray 9180 t=4, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 54273` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j54273_ray_mem : ((850683, 497664, 1614970, 944784) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 9087) (by rfl)

theorem inS_B_j54273 : inS 250093162 = true := by
  have h : rayHits (850683, 497664, 1614970, 944784) 250093162 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨263, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j54273_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j54273_ray_mem : ((940123, 497664, 7520986, 3981312) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 9180) (by rfl)

theorem inS_B0_j54273 : inS 23446234 = true := by
  have h : rayHits (940123, 497664, 7520986, 3981312) 23446234 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨4, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j54273_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j54273 : Residual11 250093162 := by
  show test4 250093162 = false ∧ (250093162 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j54273 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 250093162) :
    Collatz.StepOnGlue.Q P 250093162 :=
  stepon_of_paid_admitted hp 54273
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j54273 residual11_j54273 inS_B0_j54273 below

end PaidCerts

#print axioms PaidCerts.q_paid_j54273
