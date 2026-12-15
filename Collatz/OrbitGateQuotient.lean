import Lean

/-! Orbit-quotient calculus: exact compression of invariant-label obligations
into paid edges between canonical components. The normalizer is an assumption,
not a computable orbit oracle. No termination assertion. -/
namespace Collatz.OrbitGateQuotient

def Invariant (step : Nat → Nat) (P : Nat → Prop) : Prop :=
  ∀ x, P x ↔ P (step x)

def Respects (edge : Nat → Nat → Prop) (P : Nat → Prop) : Prop :=
  ∀ x y, edge x y → (P x ↔ P y)

def Project (normal : Nat → Nat) (paid : Nat → Nat → Prop) (u v : Nat) : Prop :=
  ∃ a b, paid a b ∧ normal a = u ∧ normal b = v

/-- Only projected paid edges survive the quotient; orbit edges disappear. -/
inductive Path (edge : Nat → Nat → Prop) : Nat → Nat → Prop where
  | refl (x : Nat) : Path edge x x
  | edge {x y : Nat} : edge x y → Path edge x y
  | symm {x y : Nat} : Path edge x y → Path edge y x
  | trans {x y z : Nat} : Path edge x y → Path edge y z → Path edge x z

theorem path_sound {edge : Nat → Nat → Prop} {P : Nat → Prop}
    (hP : Respects edge P) {x y : Nat} (h : Path edge x y) : P x ↔ P y := by
  induction h with
  | refl x => exact Iff.rfl
  | edge h => exact hP _ _ h
  | symm h ih => exact ih.symm
  | trans h k ih ik => exact ih.trans ik

theorem path_complete {edge : Nat → Nat → Prop} {x y : Nat}
    (h : ∀ P : Nat → Prop, Respects edge P → (P x ↔ P y)) : Path edge x y := by
  let P : Nat → Prop := Path edge x
  have respect : Respects edge P := by
    intro a b hab
    exact ⟨fun ha => Path.trans ha (Path.edge hab),
      fun hb => Path.trans hb (Path.symm (Path.edge hab))⟩
  exact (h P respect).mp (Path.refl x)

/-- Exact equivalence, not just a sufficient certificate. The normalizer
must preserve every orbit-invariant label and be constant along step edges. -/
theorem iff_projected_path (step normal : Nat → Nat) (paid : Nat → Nat → Prop)
    (stable : ∀ n, normal (step n) = normal n)
    (normalize : ∀ P : Nat → Prop, Invariant step P → ∀ n, P n ↔ P (normal n))
    (x y : Nat) :
    (∀ P : Nat → Prop, Invariant step P → Respects paid P → (P x ↔ P y)) ↔
      Path (Project normal paid) (normal x) (normal y) := by
  constructor
  · intro h
    apply path_complete
    intro Q hQ
    let P : Nat → Prop := fun n => Q (normal n)
    have hp : Invariant step P := by
      intro n
      change Q (normal n) ↔ Q (normal (step n))
      rw [stable]
    have hpaid : Respects paid P := by
      intro a b hab
      exact hQ _ _ ⟨a, b, hab, rfl, rfl⟩
    exact h P hp hpaid
  · intro h P hp hpaid
    have projected : Respects (Project normal paid) P := by
      intro u v huv
      obtain ⟨a, b, hab, rfl, rfl⟩ := huv
      exact (normalize P hp a).symm.trans ((hpaid a b hab).trans (normalize P hp b))
    exact (normalize P hp x).trans ((path_sound projected h).trans (normalize P hp y).symm)

/-- A path leaving u must contain an actual directed edge crossing the cut
{u}; the edge may be traversed in either orientation. -/
theorem first_crossing {edge : Nat → Nat → Prop} {u v : Nat}
    (h : Path edge u v) (hne : u ≠ v) :
    ∃ a b, edge a b ∧ ((a = u ∧ b ≠ u) ∨ (b = u ∧ a ≠ u)) := by
  classical
  apply Classical.byContradiction
  intro hn
  have respect : Respects edge (fun z => z = u) := by
    intro a b hab
    constructor
    · intro ha
      apply Classical.byContradiction
      intro hb
      exact hn ⟨a, b, hab, Or.inl ⟨ha, hb⟩⟩
    · intro hb
      apply Classical.byContradiction
      intro ha
      exact hn ⟨a, b, hab, Or.inr ⟨hb, ha⟩⟩
  exact hne ((path_sound respect h).mp rfl).symm

/-- A necessary gate witness in the original variables. A different target
component cannot be reached without a paid edge leaving the source component. -/
theorem original_crossing {normal : Nat → Nat} {paid : Nat → Nat → Prop}
    {x y : Nat} (h : Path (Project normal paid) (normal x) (normal y))
    (hne : normal x ≠ normal y) :
    ∃ a b, paid a b ∧
      ((normal a = normal x ∧ normal b ≠ normal x) ∨
       (normal b = normal x ∧ normal a ≠ normal x)) := by
  obtain ⟨u, v, ⟨a, b, hab, ha, hb⟩, hc⟩ := first_crossing h hne
  exact ⟨a, b, hab, by simpa only [ha, hb] using hc⟩

#print axioms path_sound
#print axioms path_complete
#print axioms iff_projected_path
#print axioms first_crossing
#print axioms original_crossing

end Collatz.OrbitGateQuotient
