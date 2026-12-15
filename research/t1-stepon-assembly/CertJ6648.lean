import Test4Check

/-! # T1 certificate (paid), j = 6648 (B = 30637162, B₀ = 2872234)

Regenerated with unique declaration names for the 49-case T1 assembly
(the earlier per-j packets reuse names like `ray0_mem`, so they cannot
be imported together). Witnesses recomputed from the vendored ray
table by `generate_certs.py` (computational search; every claim below
is then Lean-checked): `S(B)` ray 1334 t=35,
`S(B₀)` ray 0 t=19945, `Residual11 B` via the
reflected checker `test4_false_of`, `Covered 6648` by decide. -/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem inS_B_j6648_ray_mem : ((737115, 497664, 1243882, 839808) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 1334) (by rfl)

theorem inS_B_j6648 : inS 30637162 = true := by
  have h : rayHits (737115, 497664, 1243882, 839808) 30637162 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨35, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B_j6648_ray_mem, h⟩

set_option maxRecDepth 100000 in
theorem inS_B0_j6648_ray_mem : ((615, 576, 154, 144) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 0) (by rfl)

theorem inS_B0_j6648 : inS 2872234 = true := by
  have h : rayHits (615, 576, 154, 144) 2872234 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨19945, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, inS_B0_j6648_ray_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j6648 : Residual11 30637162 := by
  show test4 30637162 = false ∧ (30637162 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

theorem q_paid_j6648 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 30637162) :
    Collatz.StepOnGlue.Q P 30637162 :=
  stepon_of_paid_admitted hp 6648
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j6648 residual11_j6648 inS_B0_j6648 below

end PaidCerts

#print axioms PaidCerts.q_paid_j6648
