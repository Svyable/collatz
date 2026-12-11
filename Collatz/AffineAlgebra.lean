import Collatz.AffineAtlas

/-! Compositional affine bridges. A bridge has independent, fixed clocks.
It can be pulled back by an affine parameter map, reversed, or composed
without re-running search. Rank payment is a separate explicit hypothesis. -/
namespace Collatz.AffineAlgebra
open Collatz.AffineAtlas

def substitute (r : Ray) (u v : ℕ) : Ray := ⟨r.a + r.b*u, r.b*v⟩

theorem eval_substitute (r : Ray) (u v t : ℕ) :
    (substitute r u v).eval t = r.eval (u + v*t) := by
  simp only [substitute, Ray.eval]
  ring

def UniformMeet (r s : Ray) : Prop :=
  ∃ i j : ℕ, ∀ t : ℕ, collatzStep^[i] (r.eval t) = collatzStep^[j] (s.eval t)

theorem uniform_of_trace {r s : Ray} {i : ℕ} (h : trace i r = some s) :
    UniformMeet r s := by
  refine ⟨i, 0, ?_⟩
  intro t
  simpa using trace_sound i h t

theorem uniform_of_valid {c : Certificate} (h : Valid c) :
    UniformMeet c.root c.smaller := by
  obtain ⟨_, _, hl, hr⟩ := h
  exact ⟨c.leftClock, c.rightClock, fun t =>
    (trace_sound _ hl t).trans (trace_sound _ hr t).symm⟩

theorem uniform_symm {r s : Ray} (h : UniformMeet r s) : UniformMeet s r := by
  obtain ⟨i,j,h⟩ := h
  exact ⟨j,i,fun t => (h t).symm⟩

theorem uniform_trans {r s q : Ray}
    (h : UniformMeet r s) (h' : UniformMeet s q) : UniformMeet r q := by
  obtain ⟨i,j,h⟩ := h
  obtain ⟨k,l,h'⟩ := h'
  refine ⟨k+i,j+l,?_⟩
  intro t
  calc
    collatzStep^[k+i] (r.eval t) = collatzStep^[k] (collatzStep^[i] (r.eval t)) := by
      rw [Function.iterate_add_apply]
    _ = collatzStep^[k] (collatzStep^[j] (s.eval t)) := by rw [h t]
    _ = collatzStep^[k+j] (s.eval t) := by rw [Function.iterate_add_apply]
    _ = collatzStep^[j+k] (s.eval t) := by rw [Nat.add_comm k j]
    _ = collatzStep^[j] (collatzStep^[k] (s.eval t)) := by rw [Function.iterate_add_apply]
    _ = collatzStep^[j] (collatzStep^[l] (q.eval t)) := by rw [h' t]
    _ = collatzStep^[j+l] (q.eval t) := by rw [Function.iterate_add_apply]

theorem uniform_substitute {r s : Ray} (h : UniformMeet r s) (u v : ℕ) :
    UniformMeet (substitute r u v) (substitute s u v) := by
  obtain ⟨i,j,h⟩ := h
  exact ⟨i,j,fun t => by simpa only [eval_substitute] using h (u+v*t)⟩

def Smaller (r s : Ray) : Prop := s.a < r.a ∧ s.b ≤ r.b

theorem smaller_iff_pointwise (r s : Ray) :
    Smaller r s ↔ ∀ t : ℕ, s.eval t < r.eval t := by
  constructor
  · rintro ⟨ha,hb⟩ t
    have h := Nat.mul_le_mul_right t hb
    unfold Ray.eval
    omega
  · intro h
    have ha := h 0
    simp [Ray.eval] at ha
    refine ⟨ha, ?_⟩
    by_contra hn
    have hb : r.b+1 ≤ s.b := by omega
    have hm := Nat.mul_le_mul_right (r.a+1) hb
    have ht := h (r.a+1)
    unfold Ray.eval at ht
    rw [Nat.add_mul] at hm
    omega

def Contract (r s : Ray) : Prop := UniformMeet r s ∧ Smaller r s

theorem contract_substitute {r s : Ray} (h : Contract r s) (u v : ℕ) :
    Contract (substitute r u v) (substitute s u v) := by
  refine ⟨uniform_substitute h.1 u v, (smaller_iff_pointwise _ _).mpr ?_⟩
  intro t
  simpa only [eval_substitute] using (smaller_iff_pointwise _ _).mp h.2 (u+v*t)

theorem contract_compose {r s q : Ray} (h : Contract r s) (h' : Contract s q) :
    Contract r q := by
  refine ⟨uniform_trans h.1 h'.1, (smaller_iff_pointwise _ _).mpr ?_⟩
  intro t
  exact lt_trans ((smaller_iff_pointwise _ _).mp h'.2 t)
    ((smaller_iff_pointwise _ _).mp h.2 t)

/-- The first bridge may expand. Only the final comparison must contract. -/
theorem transport_contract {r s q : Ray} (h : UniformMeet r s)
    (h' : UniformMeet s q) (hs : Smaller r q) : Contract r q :=
  ⟨uniform_trans h h',hs⟩

theorem contract_escape {r s : Ray} (h : Contract r s) :
    BasinFloor.EscapeRay r.a r.b := by
  obtain ⟨⟨i,j,hm⟩, hs⟩ := h
  intro t
  exact ⟨s.eval t, (smaller_iff_pointwise _ _).mp hs t, i,j,hm t⟩

private theorem uniform_label {r s : Ray} (h : UniformMeet r s)
    {P : ℕ → Prop} (hp : BasinFloor.Invariant collatzStep P) (t : ℕ) :
    P (r.eval t) ↔ P (s.eval t) := by
  obtain ⟨i,j,h⟩ := h
  exact BasinFloor.meet_label hp ⟨i,j,h t⟩

def profileLeft (r : Ray) : Ray := ⟨10+144*r.a,144*r.b⟩
def profileRight (r : Ray) : Ray := ⟨89+1296*r.a,1296*r.b⟩

private theorem left_eval (r : Ray) (t : ℕ) :
    (profileLeft r).eval t = 10+144*r.eval t := by
  simp only [profileLeft, Ray.eval]
  ring

private theorem right_eval (r : Ray) (t : ℕ) :
    (profileRight r).eval t = 89+1296*r.eval t := by
  simp only [profileRight, Ray.eval]
  ring

/-- Two-sided profile transport. Admission and strict rank of the payer
are hypotheses, not consequences of coefficient contraction. Rank is on
profile indices here; an upstream parent rank must be pulled back explicitly. -/
theorem ranked_profile_transport {r s : Ray} {P : ℕ → Prop}
    (hp : BasinFloor.Invariant collatzStep P)
    (left : UniformMeet (profileLeft r) (profileLeft s))
    (right : UniformMeet (profileRight r) (profileRight s))
    (admitted : ℕ → Prop) (rank : ℕ → ℕ)
    (ha : ∀ t, admitted (s.eval t))
    (hr : ∀ t, rank (s.eval t) < rank (r.eval t))
    (below : ∀ t k, admitted k → rank k < rank (r.eval t) →
      (P (10+144*k) ↔ P (89+1296*k))) :
    ∀ t, P (10+144*r.eval t) ↔ P (89+1296*r.eval t) := by
  intro t
  have hl := uniform_label left hp t
  have hh := uniform_label right hp t
  rw [left_eval, left_eval] at hl
  rw [right_eval, right_eval] at hh
  exact hl.trans ((below t (s.eval t) (ha t) (hr t)).trans hh.symm)

private def cert319 : Certificate := ⟨⟨319,1536⟩,⟨239,1152⟩,⟨911,4374⟩,8,6⟩
private theorem valid319 : Valid cert319 := by decide
private def cert895 : Certificate := ⟨⟨895,1536⟩,⟨671,1152⟩,⟨3827,6561⟩,9,7⟩
private theorem valid895 : Valid cert895 := by decide
private def cert1087 : Certificate := ⟨⟨1087,1536⟩,⟨815,1152⟩,⟨3098,4374⟩,8,6⟩
private theorem valid1087 : Valid cert1087 := by decide

theorem escape_283 : BasinFloor.EscapeRay 283 12288 := by
  have h : UniformMeet (⟨283,12288⟩ : Ray) (substitute cert319.root 0 9) :=
    uniform_of_trace (i := 3) (by decide)
  have h' := uniform_substitute (uniform_of_valid valid319) 0 9
  have hs : Smaller (⟨283,12288⟩ : Ray) (substitute cert319.smaller 0 9) := by
    unfold Smaller
    decide
  exact contract_escape (transport_contract h h' hs)

theorem escape_795 : BasinFloor.EscapeRay 795 12288 := by
  have h : UniformMeet (⟨795,12288⟩ : Ray) (substitute cert895.root 0 9) :=
    uniform_of_trace (i := 3) (by decide)
  have h' := uniform_substitute (uniform_of_valid valid895) 0 9
  have hs : Smaller (⟨795,12288⟩ : Ray) (substitute cert895.smaller 0 9) := by
    unfold Smaller
    decide
  exact contract_escape (transport_contract h h' hs)

theorem escape_2331 : BasinFloor.EscapeRay 2331 12288 := by
  have h : UniformMeet (⟨2331,12288⟩ : Ray) (substitute cert1087.root 1 9) :=
    uniform_of_trace (i := 3) (by decide)
  have h' := uniform_substitute (uniform_of_valid valid1087) 1 9
  have hs : Smaller (⟨2331,12288⟩ : Ray) (substitute cert1087.smaller 1 9) := by
    unfold Smaller
    decide
  exact contract_escape (transport_contract h h' hs)

theorem escape_4891 : BasinFloor.EscapeRay 4891 12288 := by
  have h : UniformMeet (⟨4891,12288⟩ : Ray) (substitute cert895.root 3 9) :=
    uniform_of_trace (i := 3) (by decide)
  have h' := uniform_substitute (uniform_of_valid valid895) 3 9
  have hs : Smaller (⟨4891,12288⟩ : Ray) (substitute cert895.smaller 3 9) := by
    unfold Smaller
    decide
  exact contract_escape (transport_contract h h' hs)

theorem escape_6427 : BasinFloor.EscapeRay 6427 12288 := by
  have h : UniformMeet (⟨6427,12288⟩ : Ray) (substitute cert1087.root 4 9) :=
    uniform_of_trace (i := 3) (by decide)
  have h' := uniform_substitute (uniform_of_valid valid1087) 4 9
  have hs : Smaller (⟨6427,12288⟩ : Ray) (substitute cert1087.smaller 4 9) := by
    unfold Smaller
    decide
  exact contract_escape (transport_contract h h' hs)

theorem escape_8475 : BasinFloor.EscapeRay 8475 12288 := by
  have h : UniformMeet (⟨8475,12288⟩ : Ray) (substitute cert319.root 6 9) :=
    uniform_of_trace (i := 3) (by decide)
  have h' := uniform_substitute (uniform_of_valid valid319) 6 9
  have hs : Smaller (⟨8475,12288⟩ : Ray) (substitute cert319.smaller 6 9) := by
    unfold Smaller
    decide
  exact contract_escape (transport_contract h h' hs)

def ComposedCovered (n : ℕ) : Prop :=
  n % 12288 = 283 ∨
  n % 12288 = 795 ∨
  n % 12288 = 2331 ∨
  n % 12288 = 4891 ∨
  n % 12288 = 6427 ∨
  n % 12288 = 8475

private theorem escape_of_residue {n r : ℕ}
    (h : n % 12288 = r) (he : BasinFloor.EscapeRay r 12288) :
    ∃ m : ℕ, m < n ∧ BasinFloor.Meet collatzStep n m := by
  have hn : n = r+12288*(n/12288) := by
    rw [← h]
    exact (Nat.mod_add_div n 12288).symm
  rw [hn]
  exact he (n/12288)

theorem composed_covered_escape {n : ℕ} (h : ComposedCovered n) :
    ∃ m : ℕ, m < n ∧ BasinFloor.Meet collatzStep n m := by
  unfold ComposedCovered at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5
  · exact escape_of_residue h0 escape_283
  · exact escape_of_residue h1 escape_795
  · exact escape_of_residue h2 escape_2331
  · exact escape_of_residue h3 escape_4891
  · exact escape_of_residue h4 escape_6427
  · exact escape_of_residue h5 escape_8475

def ComposedFrontier : Prop :=
  ∀ n : ℕ, 1 < n → BasinFloor.FrontierMask n → ¬ AffineAtlas.Covered n →
    ¬ ComposedCovered n → ∃ m : ℕ, m < n ∧ BasinFloor.Meet collatzStep n m

theorem collatz_iff_composed_frontier : collatzConjecture ↔ ComposedFrontier := by
  rw [AffineAtlas.collatz_iff_atlas_frontier]
  constructor
  · intro h n hn hm hc _
    exact h n hn hm hc
  · intro h n hn hm hc
    classical
    by_cases hd : ComposedCovered n
    · exact composed_covered_escape hd
    · exact h n hn hm hc hd

end Collatz.AffineAlgebra

#print axioms Collatz.AffineAlgebra.eval_substitute
#print axioms Collatz.AffineAlgebra.uniform_of_trace
#print axioms Collatz.AffineAlgebra.uniform_of_valid
#print axioms Collatz.AffineAlgebra.uniform_symm
#print axioms Collatz.AffineAlgebra.uniform_trans
#print axioms Collatz.AffineAlgebra.uniform_substitute
#print axioms Collatz.AffineAlgebra.smaller_iff_pointwise
#print axioms Collatz.AffineAlgebra.contract_substitute
#print axioms Collatz.AffineAlgebra.contract_compose
#print axioms Collatz.AffineAlgebra.transport_contract
#print axioms Collatz.AffineAlgebra.contract_escape
#print axioms Collatz.AffineAlgebra.ranked_profile_transport
#print axioms Collatz.AffineAlgebra.escape_283
#print axioms Collatz.AffineAlgebra.escape_795
#print axioms Collatz.AffineAlgebra.escape_2331
#print axioms Collatz.AffineAlgebra.escape_4891
#print axioms Collatz.AffineAlgebra.escape_6427
#print axioms Collatz.AffineAlgebra.escape_8475
#print axioms Collatz.AffineAlgebra.composed_covered_escape
#print axioms Collatz.AffineAlgebra.collatz_iff_composed_frontier
