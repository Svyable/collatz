import Test4Check

/-! # Paid discharge, j = 310518 (B = 1430870122, B₀ = 134144074)

One of the 47 paid certificates through the StepOn glue. Imports the
compiled machinery (`PaidMach.olean`); this file carries only this j's
certificates. `S(1430870122)` via ray 488 at t=1134
(source 565282023 survives); `S(134144074)` via ray
14683 at t=49 (source 50304027
survives); `Residual11(1430870122)` by reflected checker `test4_false_of` (see `Test4Check.lean`; sweep bound
`B / 196609 = 7277`) and Class11 false
(`k % 19683 = 16366`); `Covered 310518` (`310518 % 256 = 246`);
`T⁵(B) = B₀` is the uniform `meeting_five`. See `J2800.md` for the
build record. Standalone check (from this directory, machinery compiled):

  LEAN_PATH=. lean -DwarningAsError=true J310518.lean
-/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem ray488_mem : ((931047, 497664, 2356714, 1259712) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 488) (by rfl)

set_option maxRecDepth 100000 in
theorem ray14683_mem : ((1532955, 995328, 4087882, 2654208) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 14683) (by rfl)

theorem inS_B_j310518 : inS 1430870122 = true := by
  have h : rayHits (931047, 497664, 2356714, 1259712) 1430870122 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨1134, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, ray488_mem, h⟩

theorem inS_B0_j310518 : inS 134144074 = true := by
  have h : rayHits (1532955, 995328, 4087882, 2654208) 134144074 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨49, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, ray14683_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j310518 : Residual11 1430870122 := by
  show test4 1430870122 = false ∧ (1430870122 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

/-- **Discharge, j = 310518.** `Q P 1430870122` from shortcut-invariance of `P`
and `Below` at `1430870122` — no `hq` hypothesis: the `q_of_sparse_below` use
is discharged for this instance by `stepon_of_paid_admitted`. -/
theorem q_paid_j310518 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 1430870122) :
    Collatz.StepOnGlue.Q P 1430870122 :=
  stepon_of_paid_admitted hp 310518
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j310518 residual11_j310518 inS_B0_j310518 below

/-- Same discharge as a direct application of `stepon_of_paid` as written,
with its `hq` hypothesis carried explicitly. -/
theorem stepon_of_paid_j310518 {P : ℕ → Prop}
    (hq : ∀ {P : ℕ → Prop} {B c : ℕ},
      S B → S c → c < B →
        Collatz.StepOnGlue.TriplingAgreementBelowWith
          (Collatz.StepOnGlue.V S) P B → (P c ↔ P (9 * c - 1)))
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 1430870122) :
    Collatz.StepOnGlue.Q P 1430870122 :=
  Collatz.StepOnGlue.stepon_of_paid (S := S) (Residual11 := Residual11)
    hq hp 310518 (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j310518 residual11_j310518 inS_B0_j310518 below

/-- `B = 1430870122` is in the finite discharged set. -/
theorem discharged_fin_j310518 : Collatz.StepOnGlue.DischargedFin 1430870122 := by
  show 1430870122 ∈ Collatz.StepOnGlue.Paid47 ∨
    1430870122 ∈ Collatz.StepOnGlue.GateFree2
  exact Or.inl (by decide)

end PaidCerts

/-! ## Transitive axiom audit -/

#print axioms PaidCerts.inS_B_j310518
#print axioms PaidCerts.inS_B0_j310518
#print axioms PaidCerts.residual11_j310518
#print axioms PaidCerts.q_paid_j310518
#print axioms PaidCerts.stepon_of_paid_j310518
#print axioms PaidCerts.discharged_fin_j310518
