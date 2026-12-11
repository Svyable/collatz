import Lean

/-!
# Finite gate certificates and obstruction traps

A rule for a goal lists all its required child goals. Alternative rules are
existential choices, not simultaneous obligations. This module is independent
of the arithmetic and of any externally supplied numerical ranking.
-/
namespace Collatz.FiniteGate

universe u
variable {α : Type u}

/-- Each allowed rule has a finite list of premises. -/
def Rules (α : Type u) := α → List α → Prop

/-- A finite derivation is the least closure under the available rules. -/
inductive Proved (rules : Rules α) : α → Prop where
  | intro {x : α} (children : List α) (valid : rules x children)
      (sub : ∀ y, y ∈ children → Proved rules y) : Proved rules x

/-- A trap intersects the premises of every available rule at its members.
A goal with no rule satisfies this condition vacuously. -/
def Trap (rules : Rules α) (S : α → Prop) : Prop :=
  ∀ x, S x → ∀ children, rules x children →
    ∃ y, y ∈ children ∧ S y

/-- Induction on certificates transports any rule-closed predicate. -/
theorem sound {rules : Rules α} {P : α → Prop}
    (closed : ∀ x children, rules x children →
      (∀ y, y ∈ children → P y) → P x)
    {x : α} (h : Proved rules x) : P x := by
  induction h with
  | intro children valid sub ih => exact closed _ children valid ih

theorem disjoint {rules : Rules α} {S : α → Prop}
    (trap : Trap rules S) {x : α} (h : Proved rules x) : ¬ S x := by
  apply sound (P := fun z => ¬ S z) _ h
  intro z children valid below hz
  obtain ⟨y, hy, hsy⟩ := trap z hz children valid
  exact below y hy hsy

/-- The unproved goals themselves form a trap. No effective decidability
or computability of the complement is claimed. -/
theorem unproved_trap (rules : Rules α) :
    Trap rules (fun x => ¬ Proved rules x) := by
  classical
  intro x hx children valid
  apply Classical.byContradiction
  intro hn
  apply hx
  apply Proved.intro children valid
  intro y hy
  apply Classical.byContradiction
  intro hny
  exact hn ⟨y, hy, hny⟩

/-- Exact obstruction duality: failure of a finite certificate is equivalent
to membership in a trap, not merely to failure of one search strategy. -/
theorem not_proved_iff_trap (rules : Rules α) (x : α) :
    ¬ Proved rules x ↔ ∃ S : α → Prop, Trap rules S ∧ S x := by
  constructor
  · intro hx
    exact ⟨fun z => ¬ Proved rules z, unproved_trap rules, hx⟩
  · intro ⟨S, ht, hx⟩ hp
    exact disjoint ht hp hx

theorem all_proved_iff_no_trap (rules : Rules α) :
    (∀ x, Proved rules x) ↔
      (∀ S : α → Prop, Trap rules S → ∀ x, ¬ S x) := by
  constructor
  · intro hp S ht x
    exact disjoint ht (hp x)
  · intro h x
    exact Classical.byContradiction (h _ (unproved_trap rules) x)

/-- Instantiate goals as comparisons, preserving the SAME invariant
predicate at each recursive premise. The arithmetic is entirely in local. -/
theorem label_transport {β : Type u} {rules : Rules α}
    (base : β → β) (left right : α → β)
    (rule_sound : ∀ P : β → Prop, (∀ z, P z ↔ P (base z)) →
      ∀ x children, rules x children →
        (∀ y, y ∈ children → (P (left y) ↔ P (right y))) →
        (P (left x) ↔ P (right x)))
    {x : α} (h : Proved rules x) (P : β → Prop)
    (hp : ∀ z, P z ↔ P (base z)) : P (left x) ↔ P (right x) :=
  sound (rule_sound P hp) h

/-- A singleton self-dependency cannot certify itself. -/
theorem self_loop_unproved (x : α) :
    ¬ Proved (fun z children => z = x ∧ children = [x]) x := by
  apply (not_proved_iff_trap _ _).mpr
  refine ⟨fun z => z = x, ?_, rfl⟩
  intro z _ children h
  obtain ⟨_, rfl⟩ := h
  exact ⟨x, by simp, rfl⟩

/-- The same loop ceases to be an obstruction when an alternative leaf exists. -/
theorem self_loop_with_exit (x : α) :
    Proved (fun z children => z = x ∧ (children = [x] ∨ children = [])) x := by
  apply Proved.intro [] ⟨rfl, Or.inr rfl⟩
  intro y hy
  simp at hy

#print axioms sound
#print axioms disjoint
#print axioms unproved_trap
#print axioms not_proved_iff_trap
#print axioms all_proved_iff_no_trap
#print axioms label_transport
#print axioms self_loop_unproved
#print axioms self_loop_with_exit

end Collatz.FiniteGate
