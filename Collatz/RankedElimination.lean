import Lean

/-!
# Ranked gate elimination

A logic-only bridge from lower-rank paid comparisons to unconditional
invariant-label transport. The base relation may be the shortcut-orbit
edges; no termination hypothesis or arithmetic rank monotonicity is used.
-/

namespace Collatz.RankedElimination

universe u

variable {α : Type u}

/-- A label respects every edge in a relation. -/
def Respects (edge : α → α → Prop) (P : α → Prop) : Prop :=
  ∀ x y, edge x y → (P x ↔ P y)

/-- The local obligation: a gate of rank r may assume only strictly cheaper
gates, under the same arbitrary base-invariant label. -/
def LocalRule (base : α → α → Prop) (gate : Nat → α → α → Prop) : Prop :=
  ∀ (P : α → Prop), Respects base P →
    ∀ r x y, gate r x y →
      (∀ s, s < r → ∀ a b, gate s a b → (P a ↔ P b)) →
      (P x ↔ P y)

/-- All ranked gates are consequences of base invariance alone. -/
def GlobalRule (base : α → α → Prop) (gate : Nat → α → α → Prop) : Prop :=
  ∀ (P : α → Prop), Respects base P →
    ∀ r x y, gate r x y → (P x ↔ P y)

/-- Lower-rank certificates eliminate all paid premises. -/
theorem local_to_global {base : α → α → Prop} {gate : Nat → α → α → Prop}
    (h : LocalRule base gate) : GlobalRule base gate := by
  intro P hp r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro x y hg
    exact h P hp r x y hg (fun s hs a b hab => ih s hs a b hab)

/-- The converse needs no induction: globally valid gates ignore payment. -/
theorem global_to_local {base : α → α → Prop} {gate : Nat → α → α → Prop}
    (h : GlobalRule base gate) : LocalRule base gate := by
  intro P hp r x y hg _
  exact h P hp r x y hg

theorem local_iff_global (base : α → α → Prop) (gate : Nat → α → α → Prop) :
    LocalRule base gate ↔ GlobalRule base gate :=
  ⟨local_to_global, global_to_local⟩

/-- A fixed label's failure has a first rank: a failing gate at or below
the original rank, with all cheaper gates valid for that same label.
This is a symbolic obstruction, not an effective decision procedure. -/
theorem first_failure (gate : Nat → α → α → Prop) (P : α → Prop)
    (r : Nat) (x y : α) (hg : gate r x y) (hf : ¬ (P x ↔ P y)) :
    ∃ s, s ≤ r ∧ ∃ a b, gate s a b ∧ ¬ (P a ↔ P b) ∧
      (∀ t, t < s → ∀ c d, gate t c d → (P c ↔ P d)) := by
  classical
  induction r using Nat.strongRecOn generalizing x y with
  | ind r ih =>
    by_cases hl : ∀ t, t < r → ∀ c d, gate t c d → (P c ↔ P d)
    · exact ⟨r, Nat.le_refl r, x, y, hg, hf, hl⟩
    · have bad : ∃ t, t < r ∧ ∃ c d, gate t c d ∧ ¬ (P c ↔ P d) := by
        apply Classical.byContradiction
        intro hn
        apply hl
        intro t ht c d hcd
        apply Classical.byContradiction
        intro hbad
        exact hn ⟨t, ht, c, d, hcd, hbad⟩
      obtain ⟨t, ht, c, d, hcd, hbad⟩ := bad
      obtain ⟨s, hs, a, b, hab, hfail, hbelow⟩ := ih t ht c d hcd hbad
      exact ⟨s, Nat.le_trans hs (Nat.le_of_lt ht), a, b, hab, hfail, hbelow⟩

/-- Specialization to the StepOn-shaped comparison rule. The admitted
domain and rank remain parameters: no sparse membership is inferred. -/
theorem step_rule_iff (step target : α → α) (admitted : α → Prop)
    (rank : α → Nat) :
    (∀ P : α → Prop, (∀ x, P x ↔ P (step x)) →
      ∀ x, admitted x →
        (∀ a, admitted a → rank a < rank x → (P a ↔ P (target a))) →
        (P x ↔ P (target x))) ↔
    (∀ P : α → Prop, (∀ x, P x ↔ P (step x)) →
      ∀ x, admitted x → (P x ↔ P (target x))) := by
  constructor
  · intro hlocal P hp x hx
    let base : α → α → Prop := fun a b => b = step a
    let gate : Nat → α → α → Prop :=
      fun r a b => admitted a ∧ rank a = r ∧ b = target a
    have hl : LocalRule base gate := by
      intro Q hQ r a b hab below
      obtain ⟨ha, hr, rfl⟩ := hab
      apply hlocal Q (fun z => hQ z (step z) rfl) a ha
      intro c hc hcr
      exact below (rank c) (hr ▸ hcr) c (target c) ⟨hc, rfl, rfl⟩
    have hb : Respects base P := by
      intro a b h
      change b = step a at h
      subst b
      exact hp a
    exact local_to_global hl P hb (rank x) x (target x) ⟨hx, rfl, rfl⟩
  · intro global P hp x hx _
    exact global P hp x hx

#print axioms step_rule_iff
#print axioms local_to_global
#print axioms global_to_local
#print axioms local_iff_global
#print axioms first_failure

end Collatz.RankedElimination
