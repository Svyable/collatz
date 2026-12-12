import Mathlib

/-! A proof-space calculus for sound local certificates with explicit dependencies.
A certificate may discharge a goal only under smaller-goal premises; coverage alone
is not a proof. See research/PROOF-SPACE-KERNEL.md. -/

namespace Collatz.ProofSpace

universe u v

/-- A local proof rule, with its actual dependencies and a strict rank relation. -/
structure Rule (α : Type u) (goal : α → Prop) (r : α → α → Prop) where
  domain : Set α
  cost : ℕ
  deps : α → α → Prop
  decreases : ∀ {x y}, deps y x → r y x
  sound : ∀ x ∈ domain, (∀ y, deps y x → goal y) → goal x

variable {α : Type u} {goal : α → Prop} {r : α → α → Prop}

/-- Coverage by a family of rules, without claiming that their premises hold. -/
def covered (C : Set (Rule α goal r)) (x : α) : Prop :=
  ∃ c ∈ C, x ∈ c.domain

/-- Coverage at a specified cost budget. -/
def bounded (C : Set (Rule α goal r)) (n : ℕ) (x : α) : Prop :=
  ∃ c ∈ C, x ∈ c.domain ∧ c.cost ≤ n

/-- The residual within a specified target domain. -/
def residual (V : Set α) (C : Set (Rule α goal r)) (x : α) : Prop :=
  x ∈ V ∧ ¬ covered C x

theorem covered_union (C E : Set (Rule α goal r)) (x : α) :
    covered (C ∪ E) x ↔ covered C x ∨ covered E x := by
  constructor
  · rintro ⟨c, hc, hx⟩
    rcases hc with hc | hc
    · exact Or.inl ⟨c, hc, hx⟩
    · exact Or.inr ⟨c, hc, hx⟩
  · rintro (⟨c, hc, hx⟩ | ⟨c, hc, hx⟩)
    · exact ⟨c, Or.inl hc, hx⟩
    · exact ⟨c, Or.inr hc, hx⟩

theorem residual_union (V : Set α) (C E : Set (Rule α goal r)) (x : α) :
    residual V (C ∪ E) x ↔ residual V C x ∧ ¬ covered E x := by
  simp only [residual, covered_union, not_or]
  exact and_assoc.symm

theorem bounded_mono {C E : Set (Rule α goal r)} (h : C ⊆ E)
    {m n : ℕ} (hmn : m ≤ n) {x : α} :
    bounded C m x → bounded E n x := by
  rintro ⟨c, hc, hx, hcost⟩
  exact ⟨c, h hc, hx, le_trans hcost hmn⟩

theorem covered_iff_exists_budget (C : Set (Rule α goal r)) (x : α) :
    covered C x ↔ ∃ n, bounded C n x := by
  constructor
  · rintro ⟨c, hc, hx⟩
    exact ⟨c.cost, c, hc, hx, le_rfl⟩
  · rintro ⟨n, c, hc, hx, _⟩
    exact ⟨c, hc, hx⟩

/-- The minimum certified budget exists precisely on covered points. -/
theorem first_budget (C : Set (Rule α goal r)) (x : α) (h : covered C x) :
    ∃ m : ℕ, ∀ n : ℕ, bounded C n x ↔ m ≤ n := by
  classical
  have ex := (covered_iff_exists_budget C x).mp h
  refine ⟨Nat.find ex, ?_⟩
  intro n
  exact ⟨fun hn => Nat.find_min' ex hn,
    fun hn => bounded_mono (C := C) (E := C) (fun _ hc => hc) hn (Nat.find_spec ex)⟩

/-- Conditional coverage suffices when every strictly smaller goal is known. -/
theorem pay {C : Set (Rule α goal r)} {x : α}
    (h : covered C x) (below : ∀ y, r y x → goal y) : goal x := by
  obtain ⟨c, hc, hx⟩ := h
  exact c.sound x hx (fun y hy => below y (c.decreases hy))

/-- A minimal failure cannot lie in any sound, rank-decreasing bridge domain. -/
theorem minimal_failure_residual {C : Set (Rule α goal r)} {V : Set α}
    {x : α} (hx : x ∈ V) (bad : ¬ goal x) (below : ∀ y, r y x → goal y) :
    residual V C x :=
  ⟨hx, fun h => bad (pay h below)⟩

/-- The exact residual reduction; the direction is residual discharge to all goals. -/
theorem close (wf : WellFounded r) (V : Set α) (C : Set (Rule α goal r))
    (outside : ∀ x, x ∉ V → goal x)
    (remaining : ∀ x, residual V C x → (∀ y, r y x → goal y) → goal x) :
    ∀ x, goal x := by
  intro x
  refine wf.induction x ?_
  intro a ih
  by_cases hv : a ∈ V
  · by_cases hc : covered C a
    · exact pay hc ih
    · exact remaining a ⟨hv, hc⟩ ih
  · exact outside a hv

/-- A representation change must lift every dependency, not just the conclusion.
The lift is local: only dependencies at the image of the new point are required. -/
def liftRule {β : Type v} {Q : β → Prop} {s : β → β → Prop}
    (c : Rule β Q s) (f : α → β)
    (back : ∀ x y, c.deps y (f x) → ∃ z, f z = y ∧ r z x) :
    Rule α (fun x => Q (f x)) r where
  domain := fun x => f x ∈ c.domain
  cost := c.cost
  deps := fun z x => r z x ∧ c.deps (f z) (f x)
  decreases := fun h => h.1
  sound := by
    intro x hx ih
    apply c.sound (f x) hx
    intro y hy
    obtain ⟨z, hz, hr⟩ := back x y hy
    have hd : c.deps (f z) (f x) := by rw [hz]; exact hy
    have hq := ih z ⟨hr, hd⟩
    simpa only [hz] using hq

/-- Pulling back a rule preserves exactly its local domain and stated cost. -/
theorem lift_domain_cost {β : Type v} {Q : β → Prop} {s : β → β → Prop}
    (c : Rule β Q s) (f : α → β)
    (back : ∀ x y, c.deps y (f x) → ∃ z, f z = y ∧ r z x) (x : α) :
    ((x ∈ (liftRule c f back).domain ↔ f x ∈ c.domain) ∧
      (liftRule c f back).cost = c.cost) :=
  ⟨Iff.rfl, rfl⟩

open scoped BigOperators

/-- Unnormalized finite coverage; works even for an empty sample. -/
noncomputable def mass (U : Finset α) (P : α → Prop) : ℕ := by
  classical
  exact ∑ x ∈ U, if P x then 1 else 0

/-- Exact marginal yield, with no independence or disjointness hypothesis. -/
theorem mass_union (U : Finset α) (P Q : α → Prop) :
    mass U (fun x => P x ∨ Q x) =
      mass U P + mass U (fun x => ¬ P x ∧ Q x) := by
  classical
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq]

theorem mass_mono (U : Finset α) {P Q : α → Prop} (h : ∀ x, P x → Q x) :
    mass U P ≤ mass U Q := by
  classical
  unfold mass
  apply Finset.sum_le_sum
  intro x hx
  by_cases hp : P x
  · simp [hp, h x hp]
  · simp [hp]

theorem marginal (U : Finset α) (C E : Set (Rule α goal r)) :
    mass U (covered (C ∪ E)) =
      mass U (covered C) + mass U (fun x => ¬ covered C x ∧ covered E x) := by
  have he : covered (C ∪ E) = fun x => covered C x ∨ covered E x :=
    funext (fun x => propext (covered_union C E x))
  rw [he]
  exact mass_union U (covered C) (covered E)

/-- The cumulative spectrum cannot decrease with more rules or a larger budget. -/
theorem budget_mass_mono (U : Finset α) {C E : Set (Rule α goal r)}
    (h : C ⊆ E) {m n : ℕ} (hmn : m ≤ n) :
    mass U (bounded C m) ≤ mass U (bounded E n) :=
  mass_mono U (fun _ => bounded_mono h hmn)

/-- A model family has full sampled coverage and still misses an actual goal.
This separates finite coverage bookkeeping from universal discharge. -/
theorem finite_sample_not_global (N : ℕ) :
    (∀ x : ℕ, x ∈ Finset.range N → x < N) ∧ ¬ (∀ x : ℕ, x < N) := by
  constructor
  · intro x hx
    exact Finset.mem_range.mp hx
  · intro h
    exact (lt_irrefl N) (h N)

#print axioms covered_union
#print axioms residual_union
#print axioms bounded_mono
#print axioms covered_iff_exists_budget
#print axioms first_budget
#print axioms pay
#print axioms minimal_failure_residual
#print axioms close
#print axioms liftRule
#print axioms lift_domain_cost
#print axioms mass_union
#print axioms mass_mono
#print axioms marginal
#print axioms budget_mass_mono
#print axioms finite_sample_not_global

end Collatz.ProofSpace
