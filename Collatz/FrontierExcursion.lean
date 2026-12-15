import Collatz.PaidConnectivity

/-! A two-level ranking interface for frontier excursions. A certificate can
leave the frontier without decreasing its primary rank, provided it spends
secondary credit. No assertion that the Collatz residual admits such ranks. -/
namespace Collatz.FrontierExcursion

open Collatz.PaidConnectivity

/-- Lexicographic descent without imposing a bound on secondary credit. -/
def Drops (major minor : ℕ → ℕ) (x y : ℕ) : Prop :=
  major y < major x ∨ (major y = major x ∧ minor y < minor x)

/-- Local certificates may be arbitrary gate-free orbit paths. The target
predicate is discharged by nested induction, not by assuming a paid gate. -/
theorem discharge {P : ℕ → Prop} {major minor : ℕ → ℕ}
    (progress : ∀ x, P x ∨ ∃ y, Drops major minor x y ∧ (P y → P x)) :
    ∀ x, P x := by
  have outer : ∀ a : ℕ, ∀ x : ℕ, major x = a → P x := by
    intro a
    induction a using Nat.strong_induction_on with
    | h a ih =>
      have inner : ∀ b : ℕ, ∀ x : ℕ, major x = a → minor x = b → P x := by
        intro b
        induction b using Nat.strong_induction_on with
        | h b jh =>
          intro x hx hb
          rcases progress x with good | ⟨y, drop, transfer⟩
          · exact good
          · apply transfer
            rcases drop with low | ⟨same, low⟩
            · exact ih (major y) (by omega) y rfl
            · exact jh (minor y) (by omega) y (same.trans hx) rfl
      intro x hx
      exact inner (minor x) x hx rfl
  intro x
  exact outer (major x) x rfl

/-- Exact frontier reduction for any invariant label. Outside the frontier,
a path must spend credit; at the frontier the label must already be known.
The orbit path has no paid comparison edges. -/
theorem frontier_iff {step : ℕ → ℕ} {P frontier : ℕ → Prop}
    {major minor : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (step x))
    (outside : ∀ x, ¬ frontier x → ∃ y, Drops major minor x y ∧
      Reach step (fun _ _ => False) x y) :
    (∀ x, P x) ↔ (∀ x, frontier x → P x) := by
  constructor
  · intro all x _
    exact all x
  · intro known
    refine discharge (P := P) (major := major) (minor := minor) ?_
    intro x
    by_cases h : frontier x
    · exact Or.inl (known x h)
    · obtain ⟨y, drop, path⟩ := outside x h
      exact Or.inr ⟨y, drop, (sound (paid := fun _ _ => False) hp (by intro a b hab; exact False.elim hab) path).mpr⟩

/-- A frontier can be compressed further if its certificates spend the
same lexicographic budget. This allows arbitrarily many intermediate
non-frontier states without requiring a fixed excursion clock. -/
theorem close_frontier {step : ℕ → ℕ} {P frontier : ℕ → Prop}
    {major minor : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (step x))
    (outside : ∀ x, ¬ frontier x → ∃ y, Drops major minor x y ∧
      Reach step (fun _ _ => False) x y)
    (inside : ∀ x, frontier x → P x ∨ ∃ y, Drops major minor x y ∧
      Reach step (fun _ _ => False) x y) :
    ∀ x, P x := by
  refine discharge (P := P) (major := major) (minor := minor) ?_
  intro x
  have h : P x ∨ ∃ y, Drops major minor x y ∧ Reach step (fun _ _ => False) x y := by
    by_cases hx : frontier x
    · exact inside x hx
    · exact Or.inr (outside x hx)
  rcases h with good | ⟨y, drop, path⟩
  · exact Or.inl good
  · exact Or.inr ⟨y, drop, (sound (paid := fun _ _ => False) hp (by intro a b hab; exact False.elim hab) path).mpr⟩

#print axioms discharge
#print axioms frontier_iff
#print axioms close_frontier

end Collatz.FrontierExcursion
