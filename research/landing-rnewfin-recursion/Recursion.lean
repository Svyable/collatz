import PaidGlue

/-! # `R_newFin` recursion: exact StepOn peeling (mirror setting)

Labels, exact:
* LEAN-CHECKED here (core-only, imports the T1 packet's `PaidGlue`):
  the general peeling equivalence for `StepOn`, its list iteration,
  monotonicity, union split, and the `R_newFin` instance
  `StepOn S Residual11 ↔ StepOn S (R_newFin Residual11)` *given*
  `StepOn S DischargedFin` (T1, merged #87, supplied in
  `Assembly.lean`).
* This is pure logic. It proves no new parent is discharged: the
  recursion says the residual obligation after T1 is *exactly*
  `R_newFin`, neither smaller (no free progress) nor larger.
  `StepOn S (R_newFin Residual11)` itself remains open; no Collatz
  claim anywhere.
-/

namespace LandingRecursion

open Collatz.StepOnGlue

/-- Peeling a discharged predicate `D` off a residual `R`. -/
def Peel (R D : ℕ → Prop) (B : ℕ) : Prop := R B ∧ ¬ D B

/-- `R_newFin` is exactly peeling `DischargedFin` off `Residual11`. -/
theorem r_newFin_eq_peel (Residual11 : ℕ → Prop) :
    R_newFin Residual11 = Peel Residual11 DischargedFin := rfl

/-- Monotonicity: `StepOn` on a larger residual restricts to a
smaller one. -/
theorem stepOn_mono {S R R' : ℕ → Prop}
    (hsub : ∀ B, R B → R' B) (h : StepOn S R') : StepOn S R :=
  fun P hp B pB hS hR below => h P hp B pB hS (hsub B hR) below

/-- Union split: `StepOn` over a union is the conjunction. -/
theorem stepOn_union_iff {S R D : ℕ → Prop} :
    StepOn S (fun B => R B ∨ D B) ↔ StepOn S R ∧ StepOn S D := by
  constructor
  · intro h
    exact ⟨stepOn_mono (fun _ hR => Or.inl hR) h,
      stepOn_mono (fun _ hD => Or.inr hD) h⟩
  · rintro ⟨hR, hD⟩ P hp B pB hS (h | h) below
    · exact hR P hp B pB hS h below
    · exact hD P hp B pB hS h below

/-- **Peeling equivalence (the recursion step).** Given `StepOn S D`,
discharging `R` is *exactly* discharging the peeled residual
`R ∧ ¬D`: forward is restriction, backward is the case split.
No hypothesis relating `R` and `D` is needed, and none is gained:
this neither shrinks nor grows the open obligation. -/
theorem stepOn_peel_iff {S R D : ℕ → Prop} (hD : StepOn S D) :
    StepOn S R ↔ StepOn S (Peel R D) := by
  constructor
  · exact stepOn_mono (fun _ h => h.1)
  · intro hP P hp B pB hS hR below
    by_cases hDB : D B
    · exact hD P hp B pB hS hDB below
    · exact hP P hp B pB hS ⟨hR, hDB⟩ below

/-- Peeling a list of discharged predicates, in order. -/
def PeelList (R : ℕ → Prop) : List (ℕ → Prop) → ℕ → Prop
  | [], B => R B
  | D :: Ds, B => PeelList (Peel R D) Ds B

/-- **List recursion.** If every `D` in the list is discharged
(`StepOn S D`), then `StepOn S R` is exactly `StepOn` on the
fully peeled residual. Each future finite discharge packet can be
appended to the list and the residual updates by this theorem
alone; the open content is always the final peeled predicate. -/
theorem stepOn_peelList_iff {S R : ℕ → Prop} {Ds : List (ℕ → Prop)}
    (hDs : ∀ D ∈ Ds, StepOn S D) :
    StepOn S R ↔ StepOn S (PeelList R Ds) := by
  induction Ds generalizing R with
  | nil => exact Iff.rfl
  | cons D Ds ih =>
    have hD : StepOn S D := hDs D List.mem_cons_self
    have hrest : ∀ D' ∈ Ds, StepOn S D' :=
      fun D' h => hDs D' (List.mem_cons_of_mem D h)
    exact (stepOn_peel_iff hD).trans (ih hrest)

/-- **`R_newFin` recursion (instance).** Given T1
(`StepOn S DischargedFin`), the full residual obligation
`StepOn S Residual11` is *exactly* `StepOn S (R_newFin Residual11)`.
Forward: restriction. Backward: the 49-case split. The right-hand
side is the open obligation; this theorem does not discharge it. -/
theorem stepOn_residual11_iff_r_newFin {S Residual11 : ℕ → Prop}
    (hT1 : StepOn S DischargedFin) :
    StepOn S Residual11 ↔ StepOn S (R_newFin Residual11) :=
  stepOn_peel_iff hT1

/-- The peeled residual is disjoint from the discharged set, by
construction. -/
theorem peel_disjoint {R D : ℕ → Prop} {B : ℕ} :
    ¬ (Peel R D B ∧ D B) := fun h => h.1.2 h.2

/-- Pointwise decomposition, conditional on the discharged set
actually sitting inside the residual (`hsub`, supplied for the 49
by their certificates in `Assembly.lean`): every residual parent
is discharged or in the peeled residual, exclusively. -/
theorem residual_eq_discharged_or_peel {R D : ℕ → Prop}
    (hsub : ∀ B, D B → R B) (B : ℕ) :
    R B ↔ D B ∨ Peel R D B := by
  constructor
  · intro hR
    by_cases hD : D B
    · exact Or.inl hD
    · exact Or.inr ⟨hR, hD⟩
  · rintro (hD | ⟨hR, -⟩)
    · exact hsub B hD
    · exact hR

end LandingRecursion

#print axioms LandingRecursion.stepOn_peel_iff
#print axioms LandingRecursion.stepOn_peelList_iff
#print axioms LandingRecursion.stepOn_residual11_iff_r_newFin
