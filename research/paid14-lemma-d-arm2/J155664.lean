import Test4Check

/-! # Paid discharge, j = 155664 (B = 717302890, B₀ = 67247146)

One of the 47 paid certificates through the StepOn glue. Imports the
compiled machinery (`PaidMach.olean`); this file carries only this j's
certificates. `S(717302890)` via ray 124 at t=2276
(source 188919279 survives); `S(67247146)` via ray
0 at t=466993 (source 268988583
survives); `Residual11(717302890)` by reflected checker `test4_false_of` (see `Test4Check.lean`; sweep bound
`B / 196609 = 3648`) and Class11 false
(`k % 19683 = 1471`); `Covered 155664` (`155664 % 256 = 16`);
`T⁵(B) = B₀` is the uniform `meeting_five`. See `J2800.md` for the
build record. Standalone check (from this directory, machinery compiled):

  LEAN_PATH=. lean -DwarningAsError=true J155664.lean
-/

namespace PaidCerts

set_option maxRecDepth 100000 in
theorem ray0_mem : ((615, 576, 154, 144) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 0) (by rfl)

set_option maxRecDepth 100000 in
theorem ray124_mem : ((138735, 82944, 526762, 314928) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 124) (by rfl)

theorem inS_B_j155664 : inS 717302890 = true := by
  have h : rayHits (138735, 82944, 526762, 314928) 717302890 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨2276, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, ray124_mem, h⟩

theorem inS_B0_j155664 : inS 67247146 = true := by
  have h : rayHits (615, 576, 154, 144) 67247146 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨466993, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, ray0_mem, h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem residual11_j155664 : Residual11 717302890 := by
  show test4 717302890 = false ∧ (717302890 - 10) / 144 % 19683 ≠ 12374
  refine ⟨test4_false_of (by decide) (by decide) (by decide) (by decide), by decide⟩

/-- **Discharge, j = 155664.** `Q P 717302890` from shortcut-invariance of `P`
and `Below` at `717302890` — no `hq` hypothesis: the `q_of_sparse_below` use
is discharged for this instance by `stepon_of_paid_admitted`. -/
theorem q_paid_j155664 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 717302890) :
    Collatz.StepOnGlue.Q P 717302890 :=
  stepon_of_paid_admitted hp 155664
    (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j155664 residual11_j155664 inS_B0_j155664 below

/-- Same discharge as a direct application of `stepon_of_paid` as written,
with its `hq` hypothesis carried explicitly. -/
theorem stepon_of_paid_j155664 {P : ℕ → Prop}
    (hq : ∀ {P : ℕ → Prop} {B c : ℕ},
      S B → S c → c < B →
        Collatz.StepOnGlue.TriplingAgreementBelowWith
          (Collatz.StepOnGlue.V S) P B → (P c ↔ P (9 * c - 1)))
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (below : Collatz.StepOnGlue.TriplingAgreementBelowWith
      (Collatz.StepOnGlue.V S) P 717302890) :
    Collatz.StepOnGlue.Q P 717302890 :=
  Collatz.StepOnGlue.stepon_of_paid (S := S) (Residual11 := Residual11)
    hq hp 155664 (by unfold Collatz.PrincipiaAdjacent.Covered; decide)
    inS_B_j155664 residual11_j155664 inS_B0_j155664 below

/-- `B = 717302890` is in the finite discharged set. -/
theorem discharged_fin_j155664 : Collatz.StepOnGlue.DischargedFin 717302890 := by
  show 717302890 ∈ Collatz.StepOnGlue.Paid47 ∨
    717302890 ∈ Collatz.StepOnGlue.GateFree2
  exact Or.inl (by decide)

end PaidCerts

/-! ## Transitive axiom audit -/

#print axioms PaidCerts.inS_B_j155664
#print axioms PaidCerts.inS_B0_j155664
#print axioms PaidCerts.residual11_j155664
#print axioms PaidCerts.q_paid_j155664
#print axioms PaidCerts.stepon_of_paid_j155664
#print axioms PaidCerts.discharged_fin_j155664
