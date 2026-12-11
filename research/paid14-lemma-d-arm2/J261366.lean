import Test4Check

/-! # Paid discharge, j = 261366 (B = 1204377706, B₀ = 112910410)

One of the 47 paid certificates through the StepOn glue. Imports the
compiled machinery (`PaidMach.olean`); this file carries only this j's
certificates. `S(1204377706)` via ray 361 at t=1433
(source 713705307 survives); `S(112910410)` via ray
12233 at t=5 (source 3304191
survives); `Residual11(1204377706)` by reflected checker `test4_false_of` (see `Test4Check.lean`; sweep bound
`B / 196609 = 6125`) and Class11 false
(`k % 19683 = 18142`); `Covered 261366` (`261366 % 256 = 246`);
`T⁵(B) = B₀` is the uniform `meeting_five`. See `J2800.md` for the
build record. Standalone check (from this directory, machinery compiled):

  LEAN_PATH=. lean -DwarningAsError=true J261366.lean
-/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem ray361_mem : ((552795, 497664, 932842, 839808) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 361) (by rfl)

set_option maxRecDepth 100000 in
theorem ray12233_mem : ((815871, 497664, 27879850, 17006112) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 12233) (by rfl)

theorem inS_B_j261366 : inS 1204377706 = true := by
  have h : rayHits (552795, 497664, 932842, 839808) 1204377706 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨1433, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, ray361_mem, h⟩

theorem inS_B0_j261366 : inS 112910410 = true := by
  have h : rayHits (815871, 497664, 27879850, 17006112) 112910410 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨5, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, ray12233_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j261366 : Residual11 1204377706 := by
  show test4 1204377706 = false ∧ (1204377706 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

/-- **Discharge, j = 261366.** `Q P 1204377706` from shortcut-invariance of `P`
and `Below` at `1204377706` — no `hq` hypothesis: the `q_of_sparse_below` use
is discharged for this instance by `stepon_of_paid_admitted`. -/
theorem q_paid_j261366 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 1204377706) :
    Collatz.StepOnGlue.Q P 1204377706 :=
  stepon_of_paid_admitted hp 261366
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j261366 residual11_j261366 inS_B0_j261366 below

/-- Same discharge as a direct application of `stepon_of_paid` as written,
with its `hq` hypothesis carried explicitly. -/
theorem stepon_of_paid_j261366 {P : ℕ → Prop}
    (hq : ∀ {P : ℕ → Prop} {B c : ℕ},
      S B → S c → c < B →
        Collatz.StepOnGlue.TriplingAgreementBelowWith
          (Collatz.StepOnGlue.V S) P B → (P c ↔ P (9 * c - 1)))
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 1204377706) :
    Collatz.StepOnGlue.Q P 1204377706 :=
  Collatz.StepOnGlue.stepon_of_paid (S := S) (Residual11 := Residual11)
    hq hp 261366 (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j261366 residual11_j261366 inS_B0_j261366 below

/-- `B = 1204377706` is in the finite discharged set. -/
theorem discharged_fin_j261366 : Collatz.StepOnGlue.DischargedFin 1204377706 := by
  show 1204377706 ∈ Collatz.StepOnGlue.Paid47 ∨
    1204377706 ∈ Collatz.StepOnGlue.GateFree2
  exact Or.inl (by decide)

end PaidCerts

/-! ## Transitive axiom audit -/

#print axioms PaidCerts.inS_B_j261366
#print axioms PaidCerts.inS_B0_j261366
#print axioms PaidCerts.residual11_j261366
#print axioms PaidCerts.q_paid_j261366
#print axioms PaidCerts.stepon_of_paid_j261366
#print axioms PaidCerts.discharged_fin_j261366
