import Lean
namespace CollatzShadow

/-- The shadow after an inverse step at remaining denominator exponent h.
The state is the shadow multiplied by 2^h. -/
inductive Head : Nat → Int → Prop where
  | start (h : Nat) : Head h ((3:Int)^h - 2^h)
  | even {h a} : Head (h+1) a → Head h a
  | odd {h a b} : Head (h+1) a → 3*b = a - (2:Int)^h → Head h b

theorem powers (h : Nat) : (2:Int)^h ≤ 3^h := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [Int.pow_succ, Int.pow_succ]
    have hp : (0:Int) ≤ 2^h := Int.le_of_lt (Int.pow_pos (by decide))
    omega

theorem head_bound {h a} (p : Head h a) : (3:Int)^h - 2^h ≤ a := by
  induction p with
  | start => exact Int.le_refl _
  | @even h a p ih =>
    rw [Int.pow_succ, Int.pow_succ] at ih
    have hp := powers h
    have hn : (0:Int) ≤ 2^h := Int.le_of_lt (Int.pow_pos (by decide))
    omega
  | @odd h a b p eq ih =>
    rw [Int.pow_succ, Int.pow_succ] at ih
    omega

inductive Tail : Int → Prop where
  | cut {a} : Head 0 a → Tail a
  | even {a} : Tail a → Tail (2*a)
  | odd {a b} : Tail a → 3*b = 2*a-1 → Tail b

theorem tail_nonnegative {a} (p : Tail a) : 0 ≤ a := by
  induction p with
  | cut p =>
    have hh := head_bound p
    simpa using hh
  | even _ ih => omega
  | odd _ eq ih => omega

/-- Division-free final implication, given the coefficients of the shadow. -/
theorem slope_payment (n m a d : Int) (hd : 0 < d) (hn : 0 ≤ n)
    (lower : a*n ≤ d*m) (upper : d*(m+1) ≤ a*(n+1)) : n ≤ m := by
  rw [Int.mul_add, Int.mul_add] at upper
  have had : d ≤ a := by omega
  have h := Int.mul_le_mul_of_nonneg_right had hn
  have hh : d*n ≤ d*m := Int.le_trans h lower
  exact Int.le_of_mul_le_mul_left hh hd

#print axioms head_bound
#print axioms tail_nonnegative
#print axioms slope_payment

def step (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3*n+1)/2
def iter : Nat → Nat → Nat
  | 0, n => n
  | k+1, n => iter k (step n)

theorem after_two_halvings (q : Nat) :
    iter 6 (15+64*q) = iter 5 (7+32*q) ∧ 15+64*q < iter 6 (15+64*q) := by
  have a0 : step (15 + 64 * q) = 23 + 96 * q := by
    unfold step
    split <;> omega
  have a1 : step (23 + 96 * q) = 35 + 144 * q := by
    unfold step
    split <;> omega
  have a2 : step (35 + 144 * q) = 53 + 216 * q := by
    unfold step
    split <;> omega
  have a3 : step (53 + 216 * q) = 80 + 324 * q := by
    unfold step
    split <;> omega
  have a4 : step (80 + 324 * q) = 40 + 162 * q := by
    unfold step
    split <;> omega
  have a5 : step (40 + 162 * q) = 20 + 81 * q := by
    unfold step
    split <;> omega
  have b0 : step (7 + 32 * q) = 11 + 48 * q := by
    unfold step
    split <;> omega
  have b1 : step (11 + 48 * q) = 17 + 72 * q := by
    unfold step
    split <;> omega
  have b2 : step (17 + 72 * q) = 26 + 108 * q := by
    unfold step
    split <;> omega
  have b3 : step (26 + 108 * q) = 13 + 54 * q := by
    unfold step
    split <;> omega
  have b4 : step (13 + 54 * q) = 20 + 81 * q := by
    unfold step
    split <;> omega
  simp only [iter, a0, a1, a2, a3, a4, a5, b0, b1, b2, b3, b4]
  exact ⟨trivial, by omega⟩

#print axioms after_two_halvings
end CollatzShadow
