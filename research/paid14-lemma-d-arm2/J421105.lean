import Test4Check

/-! # Paid discharge, j = 421105 (B = 1940455018, B₀ = 181917658)

One of the 47 paid certificates through the StepOn glue. Imports the
compiled machinery (`PaidMach.olean`); this file carries only this j's
certificates. `S(1940455018)` via ray 2720 at t=35
(source 17967175 survives); `S(181917658)` via ray
0 at t=1263316 (source 727670631
survives); `Residual11(1940455018)` by reflected checker `test4_false_of` (see `Test4Check.lean`; sweep bound
`B / 196609 = 9869`) and Class11 false
(`k % 19683 = 12210`); `Covered 421105` (`421105 % 256 = 241`);
`T⁵(B) = B₀` is the uniform `meeting_five`. See `J2800.md` for the
build record. Standalone check (from this directory, machinery compiled):

  LEAN_PATH=. lean -DwarningAsError=true J421105.lean
-/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem ray0_mem : ((615, 576, 154, 144) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 0) (by rfl)

set_option maxRecDepth 100000 in
theorem ray2720_mem : ((548935, 497664, 59285098, 53747712) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 2720) (by rfl)

theorem inS_B_j421105 : inS 1940455018 = true := by
  have h : rayHits (548935, 497664, 59285098, 53747712) 1940455018 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨35, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, ray2720_mem, h⟩

theorem inS_B0_j421105 : inS 181917658 = true := by
  have h : rayHits (615, 576, 154, 144) 181917658 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨1263316, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, ray0_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j421105 : Residual11 1940455018 := by
  show test4 1940455018 = false ∧ (1940455018 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

/-- **Discharge, j = 421105.** `Q P 1940455018` from shortcut-invariance of `P`
and `Below` at `1940455018` — no `hq` hypothesis: the `q_of_sparse_below` use
is discharged for this instance by `stepon_of_paid_admitted`. -/
theorem q_paid_j421105 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 1940455018) :
    Collatz.StepOnGlue.Q P 1940455018 :=
  stepon_of_paid_admitted hp 421105
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j421105 residual11_j421105 inS_B0_j421105 below

/-- Same discharge as a direct application of `stepon_of_paid` as written,
with its `hq` hypothesis carried explicitly. -/
theorem stepon_of_paid_j421105 {P : ℕ → Prop}
    (hq : ∀ {P : ℕ → Prop} {B c : ℕ},
      S B → S c → c < B →
        Collatz.StepOnGlue.TriplingAgreementBelowWith
          (Collatz.StepOnGlue.V S) P B → (P c ↔ P (9 * c - 1)))
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 1940455018) :
    Collatz.StepOnGlue.Q P 1940455018 :=
  Collatz.StepOnGlue.stepon_of_paid (S := S) (Residual11 := Residual11)
    hq hp 421105 (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j421105 residual11_j421105 inS_B0_j421105 below

/-- `B = 1940455018` is in the finite discharged set. -/
theorem discharged_fin_j421105 : Collatz.StepOnGlue.DischargedFin 1940455018 := by
  show 1940455018 ∈ Collatz.StepOnGlue.Paid47 ∨
    1940455018 ∈ Collatz.StepOnGlue.GateFree2
  exact Or.inl (by decide)

end PaidCerts

/-! ## Transitive axiom audit -/

#print axioms PaidCerts.inS_B_j421105
#print axioms PaidCerts.inS_B0_j421105
#print axioms PaidCerts.residual11_j421105
#print axioms PaidCerts.q_paid_j421105
#print axioms PaidCerts.stepon_of_paid_j421105
#print axioms PaidCerts.discharged_fin_j421105
