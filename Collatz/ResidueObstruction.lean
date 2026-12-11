import Collatz.FiniteGate

/-! Finite residue obstructions for the exact shortcut Collatz map.
The local shortcut definition is definitionally the formula in Engine.lean;
no Mathlib build is required for this module. No convergence assumption.
The result concerns invariant predicates, not arbitrary coverage masks. -/
namespace Collatz.ResidueObstruction

def shortcut (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def Invariant (P : Nat → Prop) : Prop := ∀ n, P n ↔ P (shortcut n)
def Period (P : Nat → Prop) (m : Nat) : Prop := ∀ n, P n ↔ P (n + m)

theorem double_label {P : Nat → Prop} (h : Invariant P) (n : Nat) :
    P n ↔ P (2*n) := by
  have he : shortcut (2*n) = n := by unfold shortcut; split <;> omega
  have hh := h (2*n)
  rw [he] at hh
  exact hh.symm

theorem odd_label {P : Nat → Prop} (h : Invariant P) (n : Nat)
    (hn : n % 2 = 1) : P n ↔ P (3*n+1) := by
  have he : 2 * shortcut n = 3*n+1 := by unfold shortcut; split <;> omega
  calc
    P n ↔ P (shortcut n) := h n
    _ ↔ P (2 * shortcut n) := double_label h (shortcut n)
    _ ↔ P (3*n+1) := by rw [he]

theorem period_mul {P : Nat → Prop} {m : Nat} (h : Period P m)
    (n k : Nat) : P n ↔ P (n+k*m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact ih.trans (h (n+k*m))

theorem triple_label {P : Nat → Prop} (h : Invariant P) {m : Nat}
    (hm : m % 2 = 1) (hp : Period P m) (n : Nat) : P n ↔ P (3*n+1) := by
  by_cases hn : n % 2 = 1
  · exact odd_label h n hn
  · have ho : (n+m) % 2 = 1 := by omega
    have he : 3*(n+m)+1 = (3*n+1)+3*m := by omega
    calc
      P n ↔ P (n+m) := hp n
      _ ↔ P (3*(n+m)+1) := odd_label h (n+m) ho
      _ ↔ P (3*n+1) := by rw [he]; exact (period_mul hp (3*n+1) 3).symm

theorem halve_period {P : Nat → Prop} (h : Invariant P) {m : Nat}
    (hm : m % 2 = 0) (hp : Period P m) : Period P (m/2) := by
  intro n
  have he : 2*(n+m/2) = 2*n+m := by omega
  calc
    P n ↔ P (2*n) := double_label h n
    _ ↔ P (2*n+m) := hp (2*n)
    _ ↔ P (n+m/2) := by rw [← he]; exact (double_label h (n+m/2)).symm

theorem third_period {P : Nat → Prop} (h : Invariant P) {m : Nat}
    (hm : m % 2 = 1) (h3 : m % 3 = 0) (hp : Period P m) :
    Period P (m/3) := by
  intro n
  have he : 3*(n+m/3)+1 = (3*n+1)+m := by omega
  calc
    P n ↔ P (3*n+1) := triple_label h hm hp n
    _ ↔ P ((3*n+1)+m) := hp (3*n+1)
    _ ↔ P (n+m/3) := by
      rw [← he]
      exact (triple_label h hm hp (n+m/3)).symm

private theorem lift_residue (n m : Nat) (hm : m % 6 = 1 ∨ m % 6 = 5) :
    ∃ k : Nat, (n+k*m) % 6 = 1 := by
  have hn : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨
      n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases hm with hm | hm
  · rcases hn with hn | hn | hn | hn | hn | hn
    · exact ⟨1, by omega⟩
    · exact ⟨0, by omega⟩
    · exact ⟨5, by omega⟩
    · exact ⟨4, by omega⟩
    · exact ⟨3, by omega⟩
    · exact ⟨2, by omega⟩
  · rcases hn with hn | hn | hn | hn | hn | hn
    · exact ⟨5, by omega⟩
    · exact ⟨0, by omega⟩
    · exact ⟨1, by omega⟩
    · exact ⟨2, by omega⟩
    · exact ⟨3, by omega⟩
    · exact ⟨4, by omega⟩

theorem coprime_period_one {P : Nat → Prop} (h : Invariant P) {m : Nat}
    (hm : m % 2 = 1) (h3 : m % 3 ≠ 0) (hp : Period P m) : Period P 1 := by
  intro n
  have hr : m % 6 = 1 ∨ m % 6 = 5 := by omega
  obtain ⟨k, hk⟩ := lift_residue n m hr
  let a := n+k*m
  let q := a/6
  have ha : a = 6*q+1 := by dsimp [a,q]; omega
  have h1 : P a ↔ P q := by
    rw [ha, show 6*q+1 = 3*(2*q)+1 by omega]
    exact (triple_label h hm hp (2*q)).symm.trans (double_label h q).symm
  have h2 : P (a+1) ↔ P q := by
    rw [ha, show 6*q+1+1 = 2*(3*q+1) by omega]
    exact (double_label h (3*q+1)).symm.trans (triple_label h hm hp q).symm
  have he : a+1 = n+1+k*m := by dsimp [a]; omega
  calc
    P n ↔ P a := period_mul hp n k
    _ ↔ P q := h1
    _ ↔ P (a+1) := h2.symm
    _ ↔ P (n+1) := by rw [he]; exact (period_mul hp (n+1) k).symm

/-- No nontrivial invariant predicate can be periodic modulo a positive modulus. -/
theorem periodic_invariant_constant {P : Nat → Prop} (h : Invariant P)
    (m : Nat) (hm : 0 < m) (hp : Period P m) : ∀ n, P n ↔ P 0 := by
  have one : Period P 1 := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases h2 : m % 2 = 0
      · exact ih (m/2) (by omega) (by omega) (halve_period h h2 hp)
      · have ho : m % 2 = 1 := by omega
        by_cases h3 : m % 3 = 0
        · exact ih (m/3) (by omega) (by omega) (third_period h ho h3 hp)
        · exact coprime_period_one h ho h3 hp
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact (one n).symm.trans ih

theorem no_periodic_separation {P : Nat → Prop} (h : Invariant P)
    (m : Nat) (hm : 0 < m) (hp : Period P m) (x y : Nat) : P x ↔ P y :=
  (periodic_invariant_constant h m hm hp x).trans
    (periodic_invariant_constant h m hm hp y).symm

/-- Positive-domain version: membership of zero is irrelevant. -/
theorem positive_periodic_constant {P : Nat → Prop}
    (h : ∀ n, 0 < n → (P n ↔ P (shortcut n)))
    (m : Nat) (hm : 0 < m) (hp : ∀ n, 0 < n → (P n ↔ P (n+m)))
    (x y : Nat) (hx : 0 < x) (hy : 0 < y) : P x ↔ P y := by
  let Q : Nat → Prop := fun n => if n = 0 then P m else P n
  have hQ : Invariant Q := by
    intro n
    by_cases hn : n = 0
    · subst n
      rfl
    · have ht : shortcut n ≠ 0 := by unfold shortcut; split <;> omega
      simpa [Q, hn, ht] using h n (by omega)
  have hpQ : Period Q m := by
    intro n
    by_cases hn : n = 0
    · subst n
      simp [Q, show m ≠ 0 by omega]
    · have ht : n+m ≠ 0 := by omega
      simpa [Q, hn, ht] using hp n (by omega)
  simpa [Q, show x ≠ 0 by omega, show y ≠ 0 by omega] using
    no_periodic_separation hQ m hm hpQ x y

/-- A concrete finite-gate rule family: a leaf at 1, and transport
along a forward or backward orbit edge. -/
def OrbitRules (step : Nat → Nat) : Collatz.FiniteGate.Rules Nat :=
  fun n children => (n = 1 ∧ children = []) ∨
    children = [step n] ∨ (∃ m, step m = n ∧ children = [m])

theorem orbit_trap_invariant {step : Nat → Nat} {S : Nat → Prop}
    (ht : Collatz.FiniteGate.Trap (OrbitRules step) S) :
    ∀ n, S n ↔ S (step n) := by
  intro n
  constructor
  · intro hn
    obtain ⟨y, hy, hs⟩ := ht n hn [step n] (Or.inr (Or.inl rfl))
    simp only [List.mem_singleton] at hy
    rwa [hy] at hs
  · intro hn
    obtain ⟨y, hy, hs⟩ := ht (step n) hn [n] (Or.inr (Or.inr ⟨n, rfl, rfl⟩))
    simp only [List.mem_singleton] at hy
    rwa [hy] at hs

theorem orbit_trap_excludes_one {step : Nat → Nat} {S : Nat → Prop}
    (ht : Collatz.FiniteGate.Trap (OrbitRules step) S) : ¬ S 1 := by
  intro h
  obtain ⟨y, hy, _⟩ := ht 1 h [] (Or.inl ⟨rfl, rfl⟩)
  simp at hy

/-- No trap for the actual shortcut formula can have a periodic positive
membership mask and a positive member. This does not exclude arbitrary traps. -/
theorem periodic_orbit_trap_no_positive {S : Nat → Prop}
    (ht : Collatz.FiniteGate.Trap (OrbitRules shortcut) S)
    (m : Nat) (hm : 0 < m) (hp : ∀ n, 0 < n → (S n ↔ S (n+m))) :
    ∀ n, 0 < n → ¬ S n := by
  intro n hn hs
  exact orbit_trap_excludes_one ht
    ((positive_periodic_constant (fun x _ => orbit_trap_invariant ht x)
      m hm hp n 1 hn (by decide)).mp hs)

/-- Extensional adapter for any engine using the same shortcut formula. -/
theorem periodic_engine_trap_no_positive {step : Nat → Nat}
    (he : ∀ n, step n = shortcut n) {S : Nat → Prop}
    (ht : Collatz.FiniteGate.Trap (OrbitRules step) S)
    (m : Nat) (hm : 0 < m) (hp : ∀ n, 0 < n → (S n ↔ S (n+m))) :
    ∀ n, 0 < n → ¬ S n := by
  have eq : step = shortcut := funext he
  subst step
  exact periodic_orbit_trap_no_positive ht m hm hp

#print axioms double_label
#print axioms odd_label
#print axioms period_mul
#print axioms triple_label
#print axioms halve_period
#print axioms third_period
#print axioms coprime_period_one
#print axioms periodic_invariant_constant
#print axioms no_periodic_separation
#print axioms positive_periodic_constant
#print axioms orbit_trap_invariant
#print axioms orbit_trap_excludes_one
#print axioms periodic_orbit_trap_no_positive
#print axioms periodic_engine_trap_no_positive
end Collatz.ResidueObstruction
