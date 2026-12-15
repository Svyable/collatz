import Test4Check

/-! # Paid discharge, j = 218358 (B = 1006196842, B₀ = 94330954)

One of the 47 paid certificates through the StepOn glue. Imports the
compiled machinery (`PaidMach.olean`); this file carries only this j's
certificates. `S(1006196842)` via ray 122 at t=3194
(source 265006575 survives); `S(94330954)` via ray
14683 at t=34 (source 35374107
survives); `Residual11(1006196842)` by reflected checker `test4_false_of` (see `Test4Check.lean`; sweep bound
`B / 196609 = 5117`) and Class11 false
(`k % 19683 = 13`); `Covered 218358` (`218358 % 256 = 246`);
`T⁵(B) = B₀` is the uniform `meeting_five`. See `J2800.md` for the
build record. Standalone check (from this directory, machinery compiled):

  LEAN_PATH=. lean -DwarningAsError=true J218358.lean
-/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem ray122_mem : ((83439, 82944, 316810, 314928) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 122) (by rfl)

set_option maxRecDepth 100000 in
theorem ray14683_mem : ((1532955, 995328, 4087882, 2654208) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 14683) (by rfl)

theorem inS_B_j218358 : inS 1006196842 = true := by
  have h : rayHits (83439, 82944, 316810, 314928) 1006196842 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨3194, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, ray122_mem, h⟩

theorem inS_B0_j218358 : inS 94330954 = true := by
  have h : rayHits (1532955, 995328, 4087882, 2654208) 94330954 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨34, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, ray14683_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j218358 : Residual11 1006196842 := by
  show test4 1006196842 = false ∧ (1006196842 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

/-- **Discharge, j = 218358.** `Q P 1006196842` from shortcut-invariance of `P`
and `Below` at `1006196842` — no `hq` hypothesis: the `q_of_sparse_below` use
is discharged for this instance by `stepon_of_paid_admitted`. -/
theorem q_paid_j218358 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 1006196842) :
    Collatz.StepOnGlue.Q P 1006196842 :=
  stepon_of_paid_admitted hp 218358
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j218358 residual11_j218358 inS_B0_j218358 below

/-- Same discharge as a direct application of `stepon_of_paid` as written,
with its `hq` hypothesis carried explicitly. -/
theorem stepon_of_paid_j218358 {P : ℕ → Prop}
    (hq : ∀ {P : ℕ → Prop} {B c : ℕ},
      S B → S c → c < B →
        Collatz.StepOnGlue.TriplingAgreementBelowWith
          (Collatz.StepOnGlue.V S) P B → (P c ↔ P (9 * c - 1)))
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 1006196842) :
    Collatz.StepOnGlue.Q P 1006196842 :=
  Collatz.StepOnGlue.stepon_of_paid (S := S) (Residual11 := Residual11)
    hq hp 218358 (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j218358 residual11_j218358 inS_B0_j218358 below

/-- `B = 1006196842` is in the finite discharged set. -/
theorem discharged_fin_j218358 : Collatz.StepOnGlue.DischargedFin 1006196842 := by
  show 1006196842 ∈ Collatz.StepOnGlue.Paid47 ∨
    1006196842 ∈ Collatz.StepOnGlue.GateFree2
  exact Or.inl (by decide)

end PaidCerts

/-! ## Transitive axiom audit -/

#print axioms PaidCerts.inS_B_j218358
#print axioms PaidCerts.inS_B0_j218358
#print axioms PaidCerts.residual11_j218358
#print axioms PaidCerts.q_paid_j218358
#print axioms PaidCerts.stepon_of_paid_j218358
#print axioms PaidCerts.discharged_fin_j218358
