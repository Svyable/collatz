import Mathlib

/-! Arithmetic core of the mixed (-1,0) profinite obstruction.
The ambient profinite chart-to-trace adapter is a separate written argument.
This file does not assert Collatz or construct a p-adic topology. -/
namespace Collatz.MixedProfinite

def invBranch (odd : Bool) (x : ℚ) : ℚ :=
  if odd then (2*x-1)/3 else 2*x

theorem inverse_ge_odd (odd : Bool) {x r : ℚ} (hr : 0 ≤ r) (h : r ≤ x) :
    invBranch true r ≤ invBranch odd x := by
  cases odd <;> simp [invBranch] <;> linarith

theorem inverse_gt_of_strict (odd : Bool) {x r : ℚ} (hr : 0 ≤ r) (h : r < x) :
    invBranch true r < invBranch odd x := by
  cases odd <;> simp [invBranch] <;> linarith

theorem even_strict {x r : ℚ} (hr : 0 ≤ r) (h : r ≤ x) :
    invBranch true r < invBranch false x := by
  simp [invBranch]
  linarith

/-- Integrality rules out the tiny negative odd inverse of a nonnegative input. -/
theorem integer_inverse_nonneg (odd : Bool) {x : ℚ} {y : ℤ} (hx : 0 ≤ x)
    (h : (y : ℚ) = invBranch odd x) : 0 ≤ (y : ℚ) := by
  by_contra hn
  have hy : y < 0 := by exact_mod_cast (lt_of_not_ge hn)
  have hy' : y ≤ -1 := by omega
  have hyq : (y : ℚ) ≤ -1 := by exact_mod_cast hy'
  cases odd <;> simp [invBranch] at h <;> linarith

theorem integer_positive_inverse (odd : Bool) {x : ℤ} {y : ℚ} (hx : 0 < (x : ℚ))
    (h : y = invBranch odd (x : ℚ)) : 0 < y := by
  have hx' : (0 : ℤ) < x := by exact_mod_cast hx
  have h1 : (1 : ℤ) ≤ x := by omega
  have hq : (1 : ℚ) ≤ (x : ℚ) := by exact_mod_cast h1
  cases odd <;> simp [invBranch] at h <;> linarith

/-- The all-odd reference path is the smallest inverse path up to its zero. -/
theorem prefix_lower {a b : ℕ} {w : ℕ → Bool} {z r : ℕ → ℚ}
    (hab : a ≤ b) (h0 : z 0 = r 0)
    (step : ∀ i < b, z (i+1) = invBranch (w i) (z i))
    (ref : ∀ i < a, r (i+1) = invBranch true (r i))
    (nonneg : ∀ i ≤ a, 0 ≤ r i) :
    ∀ i ≤ a, r i ≤ z i := by
  intro i
  induction i with
  | zero => intro _; rw [h0]
  | succ i ih =>
    intro hi
    rw [show i.succ = i+1 by rfl, step i (by omega), ref i (by omega)]
    exact inverse_ge_odd (w i) (nonneg i (by omega)) (ih (by omega))

/-- A strict deviation from the all-odd reference propagates forward to its end. -/
theorem prefix_strict_persists {a b j : ℕ} {w : ℕ → Bool} {z r : ℕ → ℚ}
    (hab : a ≤ b) (hj : j ≤ a) (start : r j < z j)
    (step : ∀ i < b, z (i+1) = invBranch (w i) (z i))
    (ref : ∀ i < a, r (i+1) = invBranch true (r i))
    (nonneg : ∀ i ≤ a, 0 ≤ r i) :
    r a < z a := by
  have all : ∀ k, j+k ≤ a → r (j+k) < z (j+k) := by
    intro k
    induction k with
    | zero => intro _; simpa using start
    | succ k ih =>
      intro hk
      rw [show j+k.succ = (j+k)+1 by omega, step (j+k) (by omega), ref (j+k) (by omega)]
      exact inverse_gt_of_strict (w (j+k)) (nonneg (j+k) (by omega)) (ih (by omega))
  simpa [Nat.add_sub_of_le hj] using all (a-j) (by omega)

/-- Once the dyadic denominator has cleared, every step preserves nonnegativity. -/
theorem tail_nonneg {a b : ℕ} {w : ℕ → Bool} {z : ℕ → ℚ}
    (hab : a ≤ b) (ha : 0 ≤ z a)
    (step : ∀ i < b, z (i+1) = invBranch (w i) (z i))
    (integral : ∀ i, a ≤ i → i ≤ b → ∃ m : ℤ, z i = m) :
    ∀ i, a ≤ i → i ≤ b → 0 ≤ z i := by
  have aux : ∀ k, a+k ≤ b → 0 ≤ z (a+k) := by
    intro k
    induction k with
    | zero => intro _; simpa using ha
    | succ k ih =>
      intro hk
      obtain ⟨m, hm⟩ := integral (a+k+1) (by omega) (by omega)
      have h := step (a+k) (by omega)
      rw [hm] at h
      have hn := integer_inverse_nonneg (w (a+k)) (ih (by omega)) h
      rw [show a+k.succ = a+k+1 by omega, hm]
      exact hn
  intro i hi hb
  simpa [Nat.add_sub_of_le hi] using aux (i-a) (by omega)

theorem tail_positive {a b j : ℕ} {w : ℕ → Bool} {z : ℕ → ℚ}
    (haj : a ≤ j) (hjb : j ≤ b) (hj : 0 < z j)
    (step : ∀ i < b, z (i+1) = invBranch (w i) (z i))
    (integral : ∀ i, a ≤ i → i ≤ b → ∃ m : ℤ, z i = m) :
    0 < z b := by
  have aux : ∀ k, j+k ≤ b → 0 < z (j+k) := by
    intro k
    induction k with
    | zero => intro _; simpa using hj
    | succ k ih =>
      intro hk
      obtain ⟨m, hm⟩ := integral (j+k) (by omega) (by omega)
      have hp := ih (by omega)
      rw [hm] at hp
      have hs := step (j+k) (by omega)
      rw [hm] at hs
      rw [show j+k.succ = j+k+1 by omega]
      exact integer_positive_inverse (w (j+k)) hp hs
  simpa [Nat.add_sub_of_le hjb] using aux (b-j) (by omega)

/-- Main arithmetic rigidity lemma: a trace ending below one is forced to
use the all-odd reference prefix and then even inverses at zero. -/
theorem mixed_trace_rigidity {a b : ℕ} {w : ℕ → Bool} {z r : ℕ → ℚ}
    (hab : a ≤ b) (h0 : z 0 = r 0) (ra : r a = 0)
    (step : ∀ i < b, z (i+1) = invBranch (w i) (z i))
    (ref : ∀ i < a, r (i+1) = invBranch true (r i))
    (nonneg : ∀ i ≤ a, 0 ≤ r i)
    (integral : ∀ i, a ≤ i → i ≤ b → ∃ m : ℤ, z i = m)
    (endSmall : z b < 1) :
    z b = 0 ∧ (∀ i < a, w i = true) ∧ (∀ i, a ≤ i → i < b → w i = false) := by
  have lower := prefix_lower hab h0 step ref nonneg
  have za : 0 ≤ z a := by simpa [ra] using lower a le_rfl
  have tail := tail_nonneg hab za step integral
  have zb : z b = 0 := by
    obtain ⟨m, hm⟩ := integral b hab le_rfl
    have hb := tail b hab le_rfl
    rw [hm] at hb endSmall
    have hm0 : 0 ≤ m := by exact_mod_cast hb
    have hm1 : m < 1 := by exact_mod_cast endSmall
    have he : m = 0 := by omega
    simp [hm, he]
  have zeroTail : ∀ i, a ≤ i → i ≤ b → z i = 0 := by
    intro i hai hib
    have hi := tail i hai hib
    by_contra hn
    have pos : 0 < z i := lt_of_le_of_ne hi (Ne.symm hn)
    have hp := tail_positive hai hib pos step integral
    linarith
  have za0 := zeroTail a le_rfl hab
  refine ⟨zb, ?_, ?_⟩
  · intro i hi
    cases hw : w i with
    | true => rfl
    | false =>
      have hs := even_strict (nonneg i (by omega)) (lower i (by omega))
      rw [← ref i hi, ← hw, ← step i (by omega)] at hs
      have h := prefix_strict_persists hab (show i+1 ≤ a by omega) hs step ref nonneg
      linarith
  · intro i hai hib
    cases hw : w i with
    | false => rfl
    | true =>
      have hs := step i hib
      rw [zeroTail i hai (by omega), zeroTail (i+1) (by omega) (by omega), hw] at hs
      norm_num [invBranch] at hs

/-- Slope comparison forces the terminal ternary coordinate below one.
A = source forward slope, M = target forward slope, c = target offset. -/
theorem terminal_lt_one {A M c y : ℚ} (hA : 0 < A)
    (hm : A ≤ M) (hc : 0 ≤ c) (eq : M*y+c = A-1) : y < 1 := by
  by_contra hn
  have hy : 1 ≤ y := le_of_not_gt hn
  have hp : 0 ≤ M*(y-1) := mul_nonneg (by linarith) (by linarith)
  nlinarith

#print axioms inverse_ge_odd
#print axioms integer_inverse_nonneg
#print axioms prefix_lower
#print axioms mixed_trace_rigidity
#print axioms terminal_lt_one

end Collatz.MixedProfinite
