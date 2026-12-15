import Test4Check

/-! # T1 certificate (paid), j = 3393 (B = 15638122, B₀ = 1466074)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 10560 t=11,
`S(B₀)` ray 0 t=10180, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 3393` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j3393_ray_mem : ((703719, 497664, 1781290, 1259712) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 10560) (by rfl)

theorem inS_B_j3393 : inS 15638122 = true := by
  have h : rayHits (703719, 497664, 1781290, 1259712) 15638122 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨11, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j3393_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j3393_ray_mem : ((615, 576, 154, 144) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 0) (by rfl)

theorem inS_B0_j3393 : inS 1466074 = true := by
  have h : rayHits (615, 576, 154, 144) 1466074 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨10180, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j3393_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j3393 : Residual11 15638122 := by
  show test4 15638122 = false ∧ (15638122 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j3393 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 15638122) :
    Collatz.StepOnGlue.Q P 15638122 :=
  stepon_of_paid_admitted hp 3393
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j3393 residual11_j3393 inS_B0_j3393 below

end PaidCerts

#print axioms PaidCerts.q_paid_j3393
