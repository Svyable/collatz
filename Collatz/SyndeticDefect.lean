import Collatz.ResidueObstruction

/-! Free variant of the Collatz invariant-label problem.
Eventual periodicity plus eventual orbit invariance forces eventual constancy.
For a nonconstant periodic tail, every late block of length twice the period
contains an actual shortcut-invariance defect. No density inference. -/
namespace Collatz.SyndeticDefect
open Collatz.ResidueObstruction

def TailPeriod (P : Nat → Prop) (N m : Nat) : Prop :=
  ∀ n, N ≤ n → (P n ↔ P (n+m))

def TailInvariant (P : Nat → Prop) (N : Nat) : Prop :=
  ∀ n, N ≤ n → (P n ↔ P (shortcut n))

def Defect (P : Nat → Prop) (n : Nat) : Prop :=
  ¬ (P n ↔ P (shortcut n))

theorem tail_shift {P : Nat → Prop} {N m : Nat}
    (hp : TailPeriod P N m) (n : Nat) (hn : N ≤ n) (k : Nat) :
    P n ↔ P (n+k*m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact ih.trans (hp (n+k*m) (by omega))

theorem shortcut_shift (n K : Nat) :
    shortcut (n+2*K) = if n % 2 = 0 then shortcut n+K else shortcut n+3*K := by
  by_cases hn : n % 2 = 0
  · have hs : (n+2*K) % 2 = 0 := by omega
    simp only [shortcut, hn, hs, ite_true]
    omega
  · have hs : ¬ (n+2*K) % 2 = 0 := by omega
    simp only [shortcut, hn, hs, ite_false]
    omega

theorem shortcut_lower (n : Nat) : n/2 ≤ shortcut n := by
  unfold shortcut
  split <;> omega

private theorem shift_large (N m : Nat) (hm : 0 < m) : N ≤ (N+1)*m := by
  have h : (N+1)*1 ≤ (N+1)*m := Nat.mul_le_mul_left (N+1) hm
  simp only [Nat.mul_one] at h
  omega

/-- Translate the tail to a globally periodic label, then descend to period one. -/
theorem tail_constant {P : Nat → Prop} {N m : Nat}
    (hp : TailPeriod P N m) (hi : TailInvariant P N) (hm : 0 < m)
    (x y : Nat) (hx : N ≤ x) (hy : N ≤ y) : P x ↔ P y := by
  let K := (N+1)*m
  have hK : N ≤ K := shift_large N m hm
  have hshift (z : Nat) (hz : N ≤ z) : P z ↔ P (z+K) :=
    tail_shift hp z hz (N+1)
  let Q : Nat → Prop := fun n => P (n+K)
  have hQp : Period Q m := by
    intro n
    change P (n+K) ↔ P (n+m+K)
    rw [show n+m+K = n+K+m by omega]
    exact hp (n+K) (by omega)
  have hQi : Invariant Q := by
    intro n
    change P (n+K) ↔ P (shortcut n+K)
    have hl : P (n+K) ↔ P (n+2*K) := by
      rw [show n+2*K = n+K+K by omega]
      exact hshift (n+K) (by omega)
    have ht := hi (n+2*K) (by omega)
    have hr : P (shortcut (n+2*K)) ↔ P (shortcut n+K) := by
      rw [shortcut_shift]
      split
      · rfl
      · rw [show shortcut n+3*K = shortcut n+K+K+K by omega]
        exact ((hshift (shortcut n+K) (by omega)).trans
          (hshift (shortcut n+K+K) (by omega))).symm
    exact hl.trans (ht.trans hr)
  exact (hshift x hx).trans ((no_periodic_separation hQi m hm hQp x y).trans
    (hshift y hy).symm)

/-- The defect predicate itself has period twice the original tail period. -/
theorem defect_period {P : Nat → Prop} {N m : Nat}
    (hp : TailPeriod P N m) (n : Nat) (hn : 2*N ≤ n) :
    Defect P n ↔ Defect P (n+2*m) := by
  have hl := tail_shift hp n (by omega) 2
  have hlow := shortcut_lower n
  have hs : N ≤ shortcut n := by omega
  have hr : P (shortcut n) ↔ P (shortcut (n+2*m)) := by
    rw [shortcut_shift]
    split
    · exact hp (shortcut n) hs
    · exact tail_shift hp (shortcut n) hs 3
  constructor
  · intro hd he
    exact hd (hl.trans (he.trans hr.symm))
  · intro hd he
    exact hd (hl.symm.trans (he.trans hr))

/-- A single nonconstant tail pair propagates to arbitrarily large cutoffs. -/
theorem disagreement_lifts {P : Nat → Prop} {N m : Nat}
    (hp : TailPeriod P N m) (hm : 0 < m)
    {x y : Nat} (hx : N ≤ x) (hy : N ≤ y) (hd : ¬ (P x ↔ P y))
    (L : Nat) :
    ∃ a b, L ≤ a ∧ L ≤ b ∧ ¬ (P a ↔ P b) := by
  have hK := shift_large L m hm
  have h1 := tail_shift hp x hx (L+1)
  have h2 := tail_shift hp y hy (L+1)
  exact ⟨x+(L+1)*m, y+(L+1)*m, by omega, by omega,
    fun he => hd (h1.trans (he.trans h2.symm))⟩

/-- Main free variant: no late block of length 2m is entirely defect-free
when the periodic tail has two different values. -/
theorem defect_in_every_block {P : Nat → Prop} {N m : Nat}
    (hp : TailPeriod P N m) (hm : 0 < m)
    {x y : Nat} (hx : N ≤ x) (hy : N ≤ y) (hd : ¬ (P x ↔ P y))
    (L : Nat) (hL : 2*N ≤ L) :
    ∃ n, L ≤ n ∧ n < L+2*m ∧ Defect P n := by
  classical
  apply Classical.byContradiction
  intro hnone
  have hi : TailInvariant P L := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases hsmall : n < L+2*m
      · apply Classical.byContradiction
        intro hbad
        exact hnone ⟨n, hn, hsmall, hbad⟩
      · have hprev := ih (n-2*m) (by omega) (by omega)
        have hper := defect_period hp (n-2*m) (by omega)
        rw [show n-2*m+2*m = n by omega] at hper
        apply Classical.byContradiction
        intro hbad
        exact (hper.mpr hbad) hprev
  have hp' : TailPeriod P L m := fun n hn => hp n (by omega)
  obtain ⟨a,b,ha,hb,hab⟩ := disagreement_lifts hp hm hx hy hd L
  exact hab (tail_constant hp' hi hm a b ha hb)

/-- Transfer arbitrary positive points beyond a cutoff by repeated doubling. -/
theorem lift_positive_label {P : Nat → Prop}
    (hi : ∀ n, 0 < n → (P n ↔ P (shortcut n)))
    (n : Nat) (hn : 0 < n) (N : Nat) :
    ∃ z, N ≤ z ∧ 0 < z ∧ (P n ↔ P z) := by
  induction N with
  | zero => exact ⟨n, by omega, hn, Iff.rfl⟩
  | succ N ih =>
    obtain ⟨z,hz,hpos,he⟩ := ih
    have ht : shortcut (2*z) = z := by unfold shortcut; split <;> omega
    have h := hi (2*z) (by omega)
    rw [ht] at h
    exact ⟨2*z, by omega, by omega, he.trans h.symm⟩

theorem eventually_periodic_positive_constant {P : Nat → Prop} {N m : Nat}
    (hi : ∀ n, 0 < n → (P n ↔ P (shortcut n)))
    (hp : TailPeriod P N m) (hm : 0 < m)
    (x y : Nat) (hx : 0 < x) (hy : 0 < y) : P x ↔ P y := by
  obtain ⟨a,ha,_,hxa⟩ := lift_positive_label hi x hx (N+1)
  obtain ⟨b,hb,_,hyb⟩ := lift_positive_label hi y hy (N+1)
  have hp' : TailPeriod P (N+1) m := fun n hn => hp n (by omega)
  have hi' : TailInvariant P (N+1) := fun n hn => hi n (by omega)
  exact hxa.trans ((tail_constant hp' hi' hm a b ha hb).trans hyb.symm)

/-- The actual orbit trap cannot be eventually periodic and contain a positive point. -/
theorem eventual_trap_no_positive {S : Nat → Prop}
    (ht : Collatz.FiniteGate.Trap (OrbitRules shortcut) S)
    {N m : Nat} (hp : TailPeriod S N m) (hm : 0 < m) :
    ∀ n, 0 < n → ¬ S n := by
  intro n hn hs
  exact orbit_trap_excludes_one ht
    ((eventually_periodic_positive_constant (fun n _ => orbit_trap_invariant ht n)
      hp hm n 1 hn (by decide)).mp hs)

/-- Positive test: a constant label has no defects. -/
theorem constant_test (n : Nat) : ¬ Defect (fun _ => True) n := by
  intro h
  exact h Iff.rfl

/-- Boundary and perturbation: changing one point preserves a periodic tail
but destroys exact invariance. -/
theorem perturbation_test : TailPeriod (fun n => n ≠ 1) 2 1 ∧
    Defect (fun n => n ≠ 1) 1 := by
  constructor
  · intro n hn
    omega
  · unfold Defect shortcut
    decide

/-- Heuristic null: an arbitrary finite all-true prefix says nothing about
the next label, absent the structural hypotheses. -/
theorem finite_prefix_null (N : Nat) :
    ∃ P : Nat → Prop, (∀ n, n ≤ N → P n) ∧ ¬ P (N+1) :=
  ⟨fun n => n ≤ N, fun _ h => h, by omega⟩

/-- Zero is a separate component; positivity cannot be silently omitted. -/
theorem zero_boundary : Invariant (fun n => n = 0) ∧
    TailPeriod (fun n => n = 0) 1 1 ∧
    ¬ ((0:Nat) = 0 ↔ (1:Nat) = 0) := by
  refine ⟨?_, ?_, by decide⟩
  · intro n
    unfold shortcut
    split <;> omega
  · intro n hn
    omega

/-- Sharpness: for the label of multiples of three, defects occur
exactly at the class 3 modulo 6. No smaller universal block factor works. -/
theorem sharp_mod_three (n : Nat) :
    Defect (fun n => n % 3 = 0) n ↔ n % 6 = 3 := by
  unfold Defect shortcut
  split <;> omega

theorem sharp_gap (k : Nat) :
    ∀ n, 6*k+4 ≤ n → n < 6*k+9 →
      ¬ Defect (fun n => n % 3 = 0) n := by
  intro n hl hu h
  have he := (sharp_mod_three n).mp h
  omega

#print axioms sharp_mod_three
#print axioms sharp_gap

#print axioms tail_shift
#print axioms shortcut_shift
#print axioms shortcut_lower
#print axioms tail_constant
#print axioms defect_period
#print axioms disagreement_lifts
#print axioms defect_in_every_block
#print axioms lift_positive_label
#print axioms eventually_periodic_positive_constant
#print axioms eventual_trap_no_positive
#print axioms constant_test
#print axioms perturbation_test
#print axioms finite_prefix_null
#print axioms zero_boundary
end Collatz.SyndeticDefect
