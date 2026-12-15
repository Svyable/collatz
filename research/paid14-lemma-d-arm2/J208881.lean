import Test4Check

/-! # Paid discharge, j = 208881 (B = 962526826, B₀ = 90236890)

One of the 47 paid certificates through the StepOn glue. Imports the
compiled machinery (`PaidMach.olean`); this file carries only this j's
certificates. `S(962526826)` via ray 126 at t=3055
(source 253505007 survives); `S(90236890)` via ray
0 at t=626644 (source 360947559
survives); `Residual11(962526826)` by reflected checker `test4_false_of` (see `Test4Check.lean`; sweep bound
`B / 196609 = 4895`) and Class11 false
(`k % 19683 = 11677`); `Covered 208881` (`208881 % 256 = 241`);
`T⁵(B) = B₀` is the uniform `meeting_five`. See `J2800.md` for the
build record. Standalone check (from this directory, machinery compiled):

  LEAN_PATH=. lean -DwarningAsError=true J208881.lean
-/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem ray0_mem : ((615, 576, 154, 144) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 0) (by rfl)

set_option maxRecDepth 100000 in
theorem ray126_mem : ((111087, 82944, 421786, 314928) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 126) (by rfl)

theorem inS_B_j208881 : inS 962526826 = true := by
  have h : rayHits (111087, 82944, 421786, 314928) 962526826 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨3055, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, ray126_mem, h⟩

theorem inS_B0_j208881 : inS 90236890 = true := by
  have h : rayHits (615, 576, 154, 144) 90236890 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨626644, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, ray0_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j208881 : Residual11 962526826 := by
  show test4 962526826 = false ∧ (962526826 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

/-- **Discharge, j = 208881.** `Q P 962526826` from shortcut-invariance of `P`
and `Below` at `962526826` — no `hq` hypothesis: the `q_of_sparse_below` use
is discharged for this instance by `stepon_of_paid_admitted`. -/
theorem q_paid_j208881 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 962526826) :
    Collatz.StepOnGlue.Q P 962526826 :=
  stepon_of_paid_admitted hp 208881
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j208881 residual11_j208881 inS_B0_j208881 below

/-- Same discharge as a direct application of `stepon_of_paid` as written,
with its `hq` hypothesis carried explicitly. -/
theorem stepon_of_paid_j208881 {P : ℕ → Prop}
    (hq : ∀ {P : ℕ → Prop} {B c : ℕ},
      S B → S c → c < B →
        Collatz.StepOnGlue.TriplingAgreementBelowWith
          (Collatz.StepOnGlue.V S) P B → (P c ↔ P (9 * c - 1)))
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 962526826) :
    Collatz.StepOnGlue.Q P 962526826 :=
  Collatz.StepOnGlue.stepon_of_paid (S := S) (Residual11 := Residual11)
    hq hp 208881 (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j208881 residual11_j208881 inS_B0_j208881 below

/-- `B = 962526826` is in the finite discharged set. -/
theorem discharged_fin_j208881 : Collatz.StepOnGlue.DischargedFin 962526826 := by
  show 962526826 ∈ Collatz.StepOnGlue.Paid47 ∨
    962526826 ∈ Collatz.StepOnGlue.GateFree2
  exact Or.inl (by decide)

end PaidCerts

/-! ## Transitive axiom audit -/

#print axioms PaidCerts.inS_B_j208881
#print axioms PaidCerts.inS_B0_j208881
#print axioms PaidCerts.residual11_j208881
#print axioms PaidCerts.q_paid_j208881
#print axioms PaidCerts.stepon_of_paid_j208881
#print axioms PaidCerts.discharged_fin_j208881
