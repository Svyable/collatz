import Mathlib

/-! Proof-space obstruction duality and exact escape criterion.
Rules are hyperedges from a set of premises to a conclusion. Derivations are
inductive (well-founded), not arbitrary cyclic justifications. -/

namespace Collatz.ProofObstruction

universe u v

/-- A rule system over a space of obligations. -/
abbrev System (α : Type u) := Set α → α → Prop

variable {α : Type u} {β : Type v}

/-- The least inductively generated closure of the rule system. -/
inductive Derives (R : System α) : α → Prop where
  | step {x : α} {p : Set α} (valid : R p x)
      (sub : ∀ y ∈ p, Derives R y) : Derives R x

/-- A predicate closed under the local rules. -/
def Closed (R : System α) (P : α → Prop) : Prop :=
  ∀ p x, R p x → (∀ y ∈ p, P y) → P x

/-- Every rule reaching an obstructed point requires an obstructed premise. -/
def Obstruction (R : System α) (O : Set α) : Prop :=
  ∀ x ∈ O, ∀ p, R p x → ∃ y ∈ p, y ∈ O

theorem sound {R : System α} {P : α → Prop} (hP : Closed R P)
    {x : α} (h : Derives R x) : P x := by
  induction h with
  | @step x p valid sub ih => exact hP p x valid ih

theorem derives_closed (R : System α) : Closed R (Derives R) := by
  intro p x h hp
  exact Derives.step h hp

theorem iff_all_closed (R : System α) (x : α) :
    Derives R x ↔ ∀ P : α → Prop, Closed R P → P x :=
  ⟨fun h _ hc => sound hc h, fun h => h (Derives R) (derives_closed R)⟩

theorem obstruction_sound {R : System α} {O : Set α}
    (ho : Obstruction R O) {x : α} (hx : x ∈ O) : ¬ Derives R x := by
  have hc : Closed R (fun z => z ∉ O) := by
    intro p z hp ih hz
    obtain ⟨y, hy, hyo⟩ := ho z hz p hp
    exact ih y hy hyo
  intro h
  exact sound hc h hx

/-- The complement of the inductive closure is the greatest obstruction. -/
theorem complement_obstruction (R : System α) :
    Obstruction R {x | ¬ Derives R x} := by
  classical
  intro x hx p hp
  by_contra h
  apply hx
  apply Derives.step hp
  intro y hy
  by_contra hy'
  exact h ⟨y, hy, hy'⟩

theorem obstruction_iff (R : System α) (x : α) :
    ¬ Derives R x ↔ ∃ O : Set α, Obstruction R O ∧ x ∈ O := by
  constructor
  · intro h
    exact ⟨{y | ¬ Derives R y}, complement_obstruction R, h⟩
  · rintro ⟨O, hO, hx⟩
    exact obstruction_sound hO hx

/-- A local simulation replaces every source rule by a target rule whose
premises are images of source premises. It need not preserve arity exactly. -/
def Simulation (R : System α) (S : System β) (f : α → β) : Prop :=
  ∀ p x, R p x → ∃ q, S q (f x) ∧ ∀ z ∈ q, ∃ y ∈ p, f y = z

theorem transport {R : System α} {S : System β} {f : α → β}
    (sim : Simulation R S f) {x : α} (h : Derives R x) :
    Derives S (f x) := by
  apply sound (P := fun y => Derives S (f y)) _ h
  intro p a hp ih
  obtain ⟨q, hq, back⟩ := sim p a hp
  apply Derives.step hq
  intro z hz
  obtain ⟨y, hy, e⟩ := back z hz
  rw [← e]
  exact ih y hy

/-- Obstructions pull back along a local simulation. -/
theorem pullback {R : System α} {S : System β} {f : α → β}
    (sim : Simulation R S f) {O : Set β} (ho : Obstruction S O) :
    Obstruction R (f ⁻¹' O) := by
  intro x hx p hp
  obtain ⟨q, hq, back⟩ := sim p x hp
  obtain ⟨z, hz, hzo⟩ := ho (f x) hx q hq
  obtain ⟨y, hy, e⟩ := back z hz
  have hyo : f y ∈ O := by
    rw [e]
    exact hzo
  exact ⟨y, hy, hyo⟩

/-- No equivalence of proof spaces follows from domain coverage alone. -/
theorem transport_nonderivable {R : System α} {S : System β} {f : α → β}
    (sim : Simulation R S f) {x : α} (h : ¬ Derives S (f x)) :
    ¬ Derives R x := fun hx => h (transport sim hx)

/-- Adding rules does not delete existing derivations. -/
def join (R S : System α) : System α := fun p x => R p x ∨ S p x

theorem join_mono (R S : System α) {x : α} (h : Derives R x) :
    Derives (join R S) x := by
  apply sound (P := Derives (join R S)) _ h
  intro p a hp ih
  exact Derives.step (Or.inl hp) ih

/-- An extension increases the derivable set iff a new rule can already
fire across the old frontier. Arbitrarily many circular rules cannot help. -/
theorem escape_iff (R S : System α) :
    (∃ x, Derives (join R S) x ∧ ¬ Derives R x) ↔
      (∃ x p, S p x ∧ ¬ Derives R x ∧ ∀ y ∈ p, Derives R y) := by
  classical
  constructor
  · rintro ⟨x, hx, hbad⟩
    by_contra h
    have hs : Closed S (Derives R) := by
      intro p a hp ih
      by_contra ha
      exact h ⟨a, p, hp, ha, ih⟩
    have hc : Closed (join R S) (Derives R) := by
      intro p a hp ih
      rcases hp with hp | hp
      · exact Derives.step hp ih
      · exact hs p a hp ih
    exact hbad (sound hc hx)
  · rintro ⟨x, p, hp, hbad, ih⟩
    refine ⟨x, Derives.step (Or.inr hp) ?_, hbad⟩
    intro y hy
    exact join_mono R S (ih y hy)

/-- A persistent obstruction survives an extension precisely when both
local systems respect its blocking property. -/
theorem obstruction_join (R S : System α) (O : Set α) :
    Obstruction (join R S) O ↔ Obstruction R O ∧ Obstruction S O := by
  constructor
  · intro h
    exact ⟨fun x hx p hp => h x hx p (Or.inl hp),
      fun x hx p hp => h x hx p (Or.inr hp)⟩
  · rintro ⟨hR, hS⟩ x hx p hp
    rcases hp with hp | hp
    · exact hR x hx p hp
    · exact hS x hx p hp

/-- Every point has a rule, but all rules simply ask for the same point. -/
def cycle : System Bool := fun p x => p = {x}

/-- Exact countermodel to equating full rule coverage with proof. -/
theorem cycle_full_coverage_no_proof :
    (∀ x : Bool, ∃ p, cycle p x) ∧ (∀ x : Bool, ¬ Derives cycle x) := by
  constructor
  · intro x
    exact ⟨{x}, rfl⟩
  · have hO : Obstruction cycle (Set.univ : Set Bool) := by
      intro x hx p hp
      exact ⟨x, by rw [show p = {x} from hp]; simp, Set.mem_univ x⟩
    intro x
    exact obstruction_sound hO (Set.mem_univ x)

#print axioms sound
#print axioms derives_closed
#print axioms iff_all_closed
#print axioms obstruction_sound
#print axioms complement_obstruction
#print axioms obstruction_iff
#print axioms transport
#print axioms pullback
#print axioms transport_nonderivable
#print axioms join_mono
#print axioms escape_iff
#print axioms obstruction_join
#print axioms cycle_full_coverage_no_proof

end Collatz.ProofObstruction
