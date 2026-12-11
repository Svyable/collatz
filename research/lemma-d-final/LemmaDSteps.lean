import LemmaDCore

/-! # Lemma D Steps 2–3 formalized: parity distribution + binomial tail

Core-only Lean (no Mathlib), Lean 4.35.0-rc2. Extends `LemmaDCore`
(Step 1: affine formula + odd-count forcing) with:

* Step 2 (parity bijection, counting form): shifting by an odd
  multiple of `2^J` preserves the first-`J` odd count and shifts
  `run J x` by that multiple of `3^(oddCount J x)`
  (`oddCount_shift`, `run_shift`). Pairing `x` with `x + 2^J` then
  gives the exact binomial distribution
  `cnt J k = binom J k`, where `cnt J k` counts
  `x < 2^J` with `oddCount J x = k` (`cnt_eq_choose`).
* Step 3 (tail bound, integer form): the weighted sum
  `∑_{x < 2^L} 3^(oddCount L x) * 2^(L - oddCount L x) = 5^L`
  (`weighted_sum`), hence for `t ≤ L`,
  `3^t * 2^(L-t) * #{x < 2^L : oddCount L x ≥ t} ≤ 5^L`
  (`tail_bound`). With `t = 3 * J / 5`, survival forcing
  (`2^J < 3^(oddCount J x + 1)`) implies `oddCount J x ≥ t`
  (`oddCount_ge_of_forcing`), because `3^5 = 243 < 256 = 2^8`
  is not needed: `27^J < 32^J` i.e. `3^(3J) < 2^(5J)` suffices.

Step 4 block injection is also formalized (`count_le_of_inj`,
`block_count_le`, `block_weighted_bound`). Not formalized
(residual, exact): the geometric block sum with real exponent
`0.98` and the finite union over the 18,822-ray table, i.e. the
final assembly `|S ∩ [0,X]| = O(X^0.98)` from the per-block
integer bound `3^(3J/5)·2^(J-3J/5)·blockCount ≤ 5^J`.
-/

namespace LemmaD

/-- Sum of `f` over `[0, n)`, by structural recursion. -/
def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumBelow f n + f n

theorem sumBelow_congr {f g : Nat → Nat} {n : Nat}
    (h : ∀ x, x < n → f x = g x) : sumBelow f n = sumBelow g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumBelow f n + f n = sumBelow g n + g n
    rw [ih (fun x hx => h x (by omega)), h n (by omega)]

theorem sumBelow_add_fun (f g : Nat → Nat) (n : Nat) :
    sumBelow (fun x => f x + g x) n = sumBelow f n + sumBelow g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumBelow (fun x => f x + g x) n + (f n + g n)
        = (sumBelow f n + f n) + (sumBelow g n + g n)
    rw [ih]; omega

theorem sumBelow_split (f : Nat → Nat) (a b : Nat) :
    sumBelow f (a + b) = sumBelow f a + sumBelow (fun x => f (a + x)) b := by
  induction b with
  | zero => simp [sumBelow]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1]
    show sumBelow f (a + b) + f (a + b)
        = sumBelow f a + (sumBelow (fun x => f (a + x)) b + f (a + b))
    rw [ih]; omega

theorem sumBelow_mono {f g : Nat → Nat} {n : Nat}
    (h : ∀ x, x < n → f x ≤ g x) : sumBelow f n ≤ sumBelow g n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    show sumBelow f n + f n ≤ sumBelow g n + g n
    have := ih (fun x hx => h x (by omega))
    have := h n (by omega)
    omega

theorem sumBelow_const_mul (c : Nat) (f : Nat → Nat) (n : Nat) :
    sumBelow (fun x => c * f x) n = c * sumBelow f n := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    show sumBelow (fun x => c * f x) n + c * f n
        = c * (sumBelow f n + f n)
    rw [ih, Nat.mul_add]

/-- `oddCount (J+1) x` split at the last iterate. -/
theorem oddCount_succ_right (J x : Nat) :
    oddCount (J + 1) x
      = oddCount J x + (if run J x % 2 = 1 then 1 else 0) := by
  induction J generalizing x with
  | zero =>
    show (if x % 2 = 1 then 1 else 0) + 0
        = 0 + (if x % 2 = 1 then 1 else 0)
    omega
  | succ J ih =>
    show (if x % 2 = 1 then 1 else 0) + oddCount (J + 1) (T x)
        = ((if x % 2 = 1 then 1 else 0) + oddCount J (T x))
          + (if run (J + 1) x % 2 = 1 then 1 else 0)
    rw [ih (T x)]
    have hrun : run (J + 1) x = run J (T x) := rfl
    rw [hrun]; omega

/-- Step 2 core: shifting by an odd multiple of `2^J` preserves the
first-`J` odd count and shifts the `J`-th iterate by the same
multiple of `3^(oddCount J x)`. -/
theorem shift_odd_multiple (J x m : Nat) (hm : m % 2 = 1) :
    oddCount J (x + m * 2 ^ J) = oddCount J x ∧
    run J (x + m * 2 ^ J) = run J x + m * 3 ^ (oddCount J x) := by
  induction J generalizing x m with
  | zero =>
    constructor
    · rfl
    · show x + m * 1 = x + m * 1
      rfl
  | succ J ih =>
    have hpow : (2 : Nat) ^ (J + 1) = 2 * 2 ^ J := Nat.pow_succ'
    have hpar : (x + m * 2 ^ (J + 1)) % 2 = x % 2 := by
      rw [hpow]
      have : m * (2 * 2 ^ J) = 2 * (m * 2 ^ J) := by ac_rfl
      rw [this]
      omega
    by_cases hx : x % 2 = 0
    · -- Even: T(x + m·2^(J+1)) = T x + m·2^J
      have hT : T (x + m * 2 ^ (J + 1)) = T x + m * 2 ^ J := by
        unfold T
        rw [ite_eq_left (by rw [hpar]; exact hx), ite_eq_left hx, hpow]
        have h1 : m * (2 * 2 ^ J) = 2 * (m * 2 ^ J) := by ac_rfl
        rw [h1]
        omega
      obtain ⟨hoc, hrun⟩ := ih (T x) m hm
      constructor
      · show (if (x + m * 2 ^ (J + 1)) % 2 = 1 then 1 else 0)
            + oddCount J (T (x + m * 2 ^ (J + 1)))
          = (if x % 2 = 1 then 1 else 0) + oddCount J (T x)
        rw [hpar, hT, hoc]
      · show run J (T (x + m * 2 ^ (J + 1)))
            = run J (T x) + m * 3 ^ ((if x % 2 = 1 then 1 else 0)
                + oddCount J (T x))
        rw [hT, hrun]
        simp [show ¬ x % 2 = 1 by omega]
    · -- Odd: T(x + m·2^(J+1)) = T x + (3m)·2^J, and 3m is odd.
      have hx1 : x % 2 = 1 := by omega
      have hT : T (x + m * 2 ^ (J + 1)) = T x + (3 * m) * 2 ^ J := by
        unfold T
        rw [ite_eq_right (by rw [hpar]; omega), ite_eq_right hx, hpow]
        have h1 : m * (2 * 2 ^ J) = 2 * (m * 2 ^ J) := by ac_rfl
        rw [h1]
        have h2 : 3 * (x + 2 * (m * 2 ^ J)) + 1
            = (3 * x + 1) + 2 * ((3 * m) * 2 ^ J) := by
          have h3 : (3 * m) * 2 ^ J = 3 * (m * 2 ^ J) := by ac_rfl
          rw [h3]; omega
        rw [h2]
        omega
      obtain ⟨hoc, hrun⟩ := ih (T x) (3 * m) (by omega)
      constructor
      · show (if (x + m * 2 ^ (J + 1)) % 2 = 1 then 1 else 0)
            + oddCount J (T (x + m * 2 ^ (J + 1)))
          = (if x % 2 = 1 then 1 else 0) + oddCount J (T x)
        rw [hpar, hT, hoc]
      · show run J (T (x + m * 2 ^ (J + 1)))
            = run J (T x) + m * 3 ^ ((if x % 2 = 1 then 1 else 0)
                + oddCount J (T x))
        rw [hT, hrun]
        simp only [hx1, ite_true]
        rw [show 1 + oddCount J (T x) = oddCount J (T x) + 1 by omega,
          Nat.pow_succ']
        have h3 : (3 * m) * 3 ^ (oddCount J (T x))
            = m * (3 * 3 ^ (oddCount J (T x))) := by ac_rfl
        rw [h3]

theorem oddCount_shift (J x : Nat) :
    oddCount J (x + 2 ^ J) = oddCount J x := by
  have h := (shift_odd_multiple J x 1 (by decide)).1
  simpa using h

theorem run_shift (J x : Nat) :
    run J (x + 2 ^ J) = run J x + 3 ^ (oddCount J x) := by
  have h := (shift_odd_multiple J x 1 (by decide)).2
  simpa using h

/-- `cnt J k` = number of `x < 2^J` with `oddCount J x = k`. -/
def cnt (J k : Nat) : Nat :=
  sumBelow (fun x => if oddCount J x = k then 1 else 0) (2 ^ J)

/-- Pairing recursion for the distribution. -/
theorem cnt_succ (J k : Nat) :
    cnt (J + 1) k = cnt J k + (if k = 0 then 0 else cnt J (k - 1)) := by
  unfold cnt
  have hpow : (2 : Nat) ^ (J + 1) = 2 ^ J + 2 ^ J := by
    rw [Nat.pow_succ']; omega
  rw [hpow, sumBelow_split]
  -- Pointwise: indicators of the pair {x, x + 2^J} sum to
  -- [oddCount J x = k] + [oddCount J x = k - 1] (k ≥ 1).
  have hpair : ∀ x : Nat,
      (if oddCount (J + 1) x = k then 1 else 0)
        + (if oddCount (J + 1) (x + 2 ^ J) = k then 1 else 0)
      = (if oddCount J x = k then 1 else 0)
        + (if k = 0 then 0 else if oddCount J x = k - 1 then 1 else 0) := by
    intro x
    rw [oddCount_succ_right J x, oddCount_succ_right J (x + 2 ^ J),
      oddCount_shift J x, run_shift J x]
    have hodd : (3 : Nat) ^ (oddCount J x) % 2 = 1 := by
      have h := Nat.pow_mod 3 (oddCount J x) 2
      simp at h
      omega
    by_cases hr : run J x % 2 = 1
    · have hr2 : (run J x + 3 ^ (oddCount J x)) % 2 = 0 := by omega
      simp only [hr, ite_true, show ¬ (run J x + 3 ^ (oddCount J x)) % 2 = 1 by omega,
        ite_false, Nat.add_zero]
      by_cases hk : k = 0 <;> by_cases h1 : oddCount J x + 1 = k <;>
        by_cases h2 : oddCount J x = k <;> by_cases h3 : oddCount J x = k - 1 <;>
        (first
          | rw [ite_eq_left hk, ite_eq_left h1, ite_eq_left h2]
          | rw [ite_eq_left hk, ite_eq_left h1, ite_eq_right h2]
          | rw [ite_eq_left hk, ite_eq_right h1, ite_eq_left h2]
          | rw [ite_eq_left hk, ite_eq_right h1, ite_eq_right h2]
          | rw [ite_eq_right hk, ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
          | rw [ite_eq_right hk, ite_eq_left h1, ite_eq_left h2, ite_eq_right h3]
          | rw [ite_eq_right hk, ite_eq_left h1, ite_eq_right h2, ite_eq_left h3]
          | rw [ite_eq_right hk, ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]
          | rw [ite_eq_right hk, ite_eq_right h1, ite_eq_left h2, ite_eq_left h3]
          | rw [ite_eq_right hk, ite_eq_right h1, ite_eq_left h2, ite_eq_right h3]
          | rw [ite_eq_right hk, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
          | rw [ite_eq_right hk, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3])
        <;> omega
    · have hr2 : (run J x + 3 ^ (oddCount J x)) % 2 = 1 := by omega
      simp only [hr, ite_false, hr2, ite_true, Nat.add_zero]
      by_cases hk : k = 0 <;> by_cases h1 : oddCount J x + 1 = k <;>
        by_cases h2 : oddCount J x = k <;> by_cases h3 : oddCount J x = k - 1 <;>
        (first
          | rw [ite_eq_left hk, ite_eq_left h1, ite_eq_left h2]
          | rw [ite_eq_left hk, ite_eq_left h1, ite_eq_right h2]
          | rw [ite_eq_left hk, ite_eq_right h1, ite_eq_left h2]
          | rw [ite_eq_left hk, ite_eq_right h1, ite_eq_right h2]
          | rw [ite_eq_right hk, ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
          | rw [ite_eq_right hk, ite_eq_left h1, ite_eq_left h2, ite_eq_right h3]
          | rw [ite_eq_right hk, ite_eq_left h1, ite_eq_right h2, ite_eq_left h3]
          | rw [ite_eq_right hk, ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]
          | rw [ite_eq_right hk, ite_eq_right h1, ite_eq_left h2, ite_eq_left h3]
          | rw [ite_eq_right hk, ite_eq_right h1, ite_eq_left h2, ite_eq_right h3]
          | rw [ite_eq_right hk, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
          | rw [ite_eq_right hk, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3])
        <;> omega
  have hsum := sumBelow_congr (n := 2 ^ J) (fun x _ => hpair x)
  rw [sumBelow_add_fun, sumBelow_add_fun] at hsum
  have htail : sumBelow
        (fun x => if k = 0 then 0
          else if oddCount J x = k - 1 then 1 else 0) (2 ^ J)
      = if k = 0 then 0 else cnt J (k - 1) := by
    by_cases hk : k = 0
    · simp only [hk, ite_true]
      induction (2 ^ J) with
      | zero => rfl
      | succ n ih => show sumBelow _ n + 0 = 0; rw [ih]
    · simp only [hk, ite_false]
      rfl
  rw [htail] at hsum
  have hcomm2 : sumBelow (fun x => if oddCount (J + 1) (2 ^ J + x) = k then 1 else 0)
        (2 ^ J)
      = sumBelow (fun x => if oddCount (J + 1) (x + 2 ^ J) = k then 1 else 0)
        (2 ^ J) :=
    sumBelow_congr (fun x _ => by rw [Nat.add_comm (2 ^ J) x])
  rw [hcomm2]
  exact hsum

/-- Binomial coefficient by Pascal recursion (core-only; `Nat.choose`
is not in `Init`). -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Step 2, counting form: the odd-count distribution over a complete
residue system mod `2^J` is exactly binomial. -/
theorem cnt_eq_binom (J k : Nat) : cnt J k = binom J k := by
  induction J generalizing k with
  | zero =>
    unfold cnt
    show sumBelow (fun x => if oddCount 0 x = k then 1 else 0) 1
        = binom 0 k
    cases k with
    | zero => decide
    | succ k =>
      show sumBelow (fun x => if oddCount 0 x = k + 1 then 1 else 0) 1 = 0
      simp [sumBelow, oddCount]
  | succ J ih =>
    rw [cnt_succ, ih k]
    cases k with
    | zero =>
      simp [binom]
    | succ k =>
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false,
        Nat.add_sub_cancel]
      rw [ih k]
      show binom J (k + 1) + binom J k = binom (J + 1) (k + 1)
      show binom J (k + 1) + binom J k = binom J k + binom J (k + 1)
      omega

/-- Weighted sum over a complete residue system. -/
def weighted (L : Nat) : Nat :=
  sumBelow (fun x => 3 ^ (oddCount L x) * 2 ^ (L - oddCount L x)) (2 ^ L)

theorem oddCount_le (J x : Nat) : oddCount J x ≤ J := by
  induction J generalizing x with
  | zero => exact Nat.zero_le _
  | succ J ih =>
    show (if x % 2 = 1 then 1 else 0) + oddCount J (T x) ≤ J + 1
    have := ih (T x)
    split <;> omega

theorem weighted_succ (L : Nat) : weighted (L + 1) = 5 * weighted L := by
  unfold weighted
  have hpow : (2 : Nat) ^ (L + 1) = 2 ^ L + 2 ^ L := by
    rw [Nat.pow_succ']; omega
  rw [hpow, sumBelow_split]
  have hpair : ∀ x : Nat,
      3 ^ (oddCount (L + 1) x) * 2 ^ (L + 1 - oddCount (L + 1) x)
        + 3 ^ (oddCount (L + 1) (x + 2 ^ L))
            * 2 ^ (L + 1 - oddCount (L + 1) (x + 2 ^ L))
      = 5 * (3 ^ (oddCount L x) * 2 ^ (L - oddCount L x)) := by
    intro x
    rw [oddCount_succ_right L x, oddCount_succ_right L (x + 2 ^ L),
      oddCount_shift L x, run_shift L x]
    have hodd : (3 : Nat) ^ (oddCount L x) % 2 = 1 := by
      have h := Nat.pow_mod 3 (oddCount L x) 2
      simp at h
      omega
    have ho : oddCount L x ≤ L := oddCount_le L x
    by_cases hr : run L x % 2 = 1
    · have hr2 : ¬ (run L x + 3 ^ (oddCount L x)) % 2 = 1 := by omega
      simp only [hr, ite_true, hr2, ite_false, Nat.add_zero]
      -- weights: 3^(o+1)·2^(L-o) + 3^o·2^(L+1-o) = 5·3^o·2^(L-o)
      have e1 : L + 1 - (oddCount L x + 1) = L - oddCount L x := by omega
      have e2 : L + 1 - oddCount L x = (L - oddCount L x) + 1 := by omega
      rw [e1, e2, Nat.pow_succ', Nat.pow_succ']
      -- (3·3^o)·2^(L-o) + 3^o·(2·2^(L-o)) = 5·(3^o·2^(L-o))
      have hA : (3 * 3 ^ (oddCount L x)) * 2 ^ (L - oddCount L x)
          = 3 * (3 ^ (oddCount L x) * 2 ^ (L - oddCount L x)) := by
        rw [Nat.mul_assoc]
      have hB : 3 ^ (oddCount L x) * (2 * 2 ^ (L - oddCount L x))
          = 2 * (3 ^ (oddCount L x) * 2 ^ (L - oddCount L x)) := by
        rw [Nat.mul_comm (3 ^ (oddCount L x)) (2 * 2 ^ (L - oddCount L x)),
          Nat.mul_assoc, Nat.mul_comm (2 ^ (L - oddCount L x))
            (3 ^ (oddCount L x))]
      rw [hA, hB]; omega
    · have hr2 : (run L x + 3 ^ (oddCount L x)) % 2 = 1 := by omega
      simp only [show ¬ run L x % 2 = 1 by omega, ite_false, hr2, ite_true,
        Nat.add_zero]
      have e1 : L + 1 - oddCount L x = (L - oddCount L x) + 1 := by omega
      have e2 : L + 1 - (oddCount L x + 1) = L - oddCount L x := by omega
      rw [e1, e2, Nat.pow_succ', Nat.pow_succ']
      have hA : 3 ^ (oddCount L x) * (2 * 2 ^ (L - oddCount L x))
          = 2 * (3 ^ (oddCount L x) * 2 ^ (L - oddCount L x)) := by
        rw [Nat.mul_comm (3 ^ (oddCount L x)) (2 * 2 ^ (L - oddCount L x)),
          Nat.mul_assoc, Nat.mul_comm (2 ^ (L - oddCount L x))
            (3 ^ (oddCount L x))]
      have hB : (3 * 3 ^ (oddCount L x)) * 2 ^ (L - oddCount L x)
          = 3 * (3 ^ (oddCount L x) * 2 ^ (L - oddCount L x)) := by
        rw [Nat.mul_assoc]
      rw [hA, hB]; omega
  have hsum := sumBelow_congr (n := 2 ^ L) (fun x _ => hpair x)
  rw [sumBelow_add_fun] at hsum
  have hcomm2 : sumBelow (fun x => 3 ^ (oddCount (L + 1) (2 ^ L + x))
          * 2 ^ (L + 1 - oddCount (L + 1) (2 ^ L + x))) (2 ^ L)
      = sumBelow (fun x => 3 ^ (oddCount (L + 1) (x + 2 ^ L))
          * 2 ^ (L + 1 - oddCount (L + 1) (x + 2 ^ L))) (2 ^ L) :=
    sumBelow_congr (fun x _ => by rw [Nat.add_comm (2 ^ L) x])
  rw [hcomm2, hsum, sumBelow_const_mul]

theorem weighted_eq (L : Nat) : weighted L = 5 ^ L := by
  induction L with
  | zero => decide
  | succ L ih =>
    rw [weighted_succ, ih, Nat.pow_succ']

/-- Tail count: `#{x < 2^L : oddCount L x ≥ t}`. -/
def tailCnt (L t : Nat) : Nat :=
  sumBelow (fun x => if t ≤ oddCount L x then 1 else 0) (2 ^ L)

/-- Step 3, integer tail bound. -/
theorem tail_bound (L t : Nat) (ht : t ≤ L) :
    3 ^ t * 2 ^ (L - t) * tailCnt L t ≤ 5 ^ L := by
  rw [← weighted_eq L]
  unfold tailCnt weighted
  rw [← sumBelow_const_mul]
  apply sumBelow_mono
  intro x _
  by_cases hx : t ≤ oddCount L x
  · simp only [hx, ite_true, Nat.mul_one]
    -- 3^t·2^(L-t) ≤ 3^o·2^(L-o) for t ≤ o ≤ L
    have ho : oddCount L x ≤ L := oddCount_le L x
    -- Multiply both sides by 2^(o-t): LHS·2^(o-t) = 3^t·2^(L-t+o-t)… use
    -- the factorization 3^o·2^(L-o)·2^(o-t) = 3^o·2^(L-t)
    -- and 3^t·2^(L-t)·2^(o-t) ≤ 3^o·2^(L-t) since 3^t·2^(o-t) ≤ 3^o.
    refine Nat.le_of_mul_le_mul_right (c := 2 ^ (oddCount L x - t)) ?_
      (Nat.pow_pos (by decide))
    have e1 : (3 ^ t * 2 ^ (L - t)) * 2 ^ (oddCount L x - t)
        = (3 ^ t * 2 ^ (oddCount L x - t)) * 2 ^ (L - t) := by ac_rfl
    have e2 : (3 ^ (oddCount L x) * 2 ^ (L - oddCount L x))
          * 2 ^ (oddCount L x - t)
        = 3 ^ (oddCount L x) * 2 ^ (L - t) := by
      rw [Nat.mul_assoc, ← Nat.pow_add,
        show L - oddCount L x + (oddCount L x - t) = L - t by omega]
    rw [e1, e2]
    apply Nat.mul_le_mul_right
    -- 3^t * 2^(o-t) ≤ 3^t * 3^(o-t) = 3^o
    calc 3 ^ t * 2 ^ (oddCount L x - t)
        ≤ 3 ^ t * 3 ^ (oddCount L x - t) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = 3 ^ (oddCount L x) := by
          rw [← Nat.pow_add]
          have : t + (oddCount L x - t) = oddCount L x := by omega
          rw [this]
  · simp [hx]

/-- Survival forcing implies odd count at least `3J/5`:
if `oddCount J x < 3J/5` then `5·(oddCount+1) ≤ 3J`, so
`3^(5·(oddCount+1)) ≤ 3^(3J) = 27^J < 32^J = 2^(5J)`,
contradicting `2^J < 3^(oddCount+1)`. -/
theorem oddCount_ge_of_forcing {J x : Nat}
    (h : 2 ^ J < 3 ^ (oddCount J x + 1)) :
    3 * J / 5 ≤ oddCount J x := by
  by_cases hgoal : 3 * J / 5 ≤ oddCount J x
  · exact hgoal
  exfalso
  have hcon : oddCount J x < 3 * J / 5 := Nat.lt_of_not_ge hgoal
  -- 5 * (oddCount + 1) ≤ 3 * J
  have h5 : 5 * (oddCount J x + 1) ≤ 3 * J := by omega
  -- (3^(o+1))^5 ≤ 3^(3J) and (2^J)^5 = 2^(5J); 27^J < 32^J for J ≥ 1;
  -- J = 0 is vacuous since then 3J/5 = 0 ≤ o.
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp at hcon
  · have hpow5 : (3 ^ (oddCount J x + 1)) ^ 5 ≤ 3 ^ (3 * J) := by
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega : (oddCount J x + 1) * 5 ≤ 3 * J)
    have h2732 : (3 : Nat) ^ (3 * J) < 2 ^ (5 * J) := by
      have e1 : (3 : Nat) ^ (3 * J) = 27 ^ J := by
        rw [Nat.pow_mul]
      have e2 : (2 : Nat) ^ (5 * J) = 32 ^ J := by
        rw [Nat.pow_mul]
      rw [e1, e2]
      exact Nat.pow_lt_pow_left (by decide) (by omega)
    have hpow5' : (2 ^ J) ^ 5 < (3 ^ (oddCount J x + 1)) ^ 5 :=
      Nat.pow_lt_pow_left h (by decide)
    have e3 : (2 ^ J) ^ 5 = 2 ^ (5 * J) := by
      rw [← Nat.pow_mul]
      have : J * 5 = 5 * J := by omega
      rw [this]
    omega

/-- Step 3 assembled for one dyadic block, counting form:
the number of residues `x < 2^J` that can survive at horizon `J`
(odd count at least `3J/5`) satisfies the integer tail bound. -/
theorem block_tail_bound (J : Nat) :
    3 ^ (3 * J / 5) * 2 ^ (J - 3 * J / 5) * tailCnt J (3 * J / 5)
      ≤ 5 ^ J :=
  tail_bound J (3 * J / 5) (by omega)


/-! ### Step 4 (block injection): counting an injective image -/

theorem sumBelow_eq_zero {f : Nat → Nat} {n : Nat}
    (h : ∀ x, x < n → f x = 0) : sumBelow f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumBelow f n + f n = 0
    rw [ih (fun x hx => h x (by omega)), h n (by omega)]

theorem sumBelow_swap (g : Nat → Nat → Nat) (n N : Nat) :
    sumBelow (fun i => sumBelow (g i) N) n
      = sumBelow (fun x => sumBelow (fun i => g i x) n) N := by
  induction n with
  | zero =>
    show 0 = sumBelow (fun x => sumBelow (fun i => g i x) 0) N
    exact (sumBelow_eq_zero (fun x _ => rfl)).symm
  | succ n ih =>
    show sumBelow (fun i => sumBelow (g i) N) n + sumBelow (g n) N
        = sumBelow (fun x => sumBelow (fun i => g i x) (n + 1)) N
    rw [ih, ← sumBelow_add_fun]
    exact sumBelow_congr (fun x _ => rfl)

/-- Injection counting: if `f` is injective on the support of `Q`
below `n`, maps it into `[0, N)`, and `P` holds on the image, then
the `Q`-count is at most the `P`-count. -/
theorem count_le_of_inj {Q P : Nat → Bool} {f : Nat → Nat} {n N : Nat}
    (hinj : ∀ i j, i < n → j < n → Q i = true → Q j = true →
      f i = f j → i = j)
    (hN : ∀ i, i < n → Q i = true → f i < N)
    (hP : ∀ i, i < n → Q i = true → P (f i) = true) :
    sumBelow (fun i => if Q i = true then 1 else 0) n
      ≤ sumBelow (fun x => if P x = true then 1 else 0) N := by
  -- LHS = ∑_i ∑_{x<N} [Q i]·[f i = x] = ∑_{x<N} ∑_i [Q i]·[f i = x]
  have hinner : ∀ i, i < n →
      (if Q i = true then 1 else 0)
        = sumBelow (fun x => (if Q i = true then 1 else 0)
            * (if f i = x then 1 else 0)) N := by
    intro i hi
    by_cases hQ : Q i = true
    · rw [ite_eq_left hQ]
      -- sum over x<N of [f i = x] is 1 since f i < N
      have h1 : ∀ (M : Nat), f i < M →
          sumBelow (fun x => (1 : Nat) * (if f i = x then 1 else 0)) M = 1 := by
        intro M
        induction M with
        | zero => intro hlt; omega
        | succ M ih =>
          intro hlt
          show sumBelow (fun x => (1 : Nat) * (if f i = x then 1 else 0)) M
              + 1 * (if f i = M then 1 else 0) = 1
          by_cases hfi : f i = M
          · rw [ite_eq_left hfi]
            have hz : sumBelow (fun x => (1 : Nat) * (if f i = x then 1 else 0)) M
                = 0 := by
              apply sumBelow_eq_zero
              intro x hx
              rw [ite_eq_right (by omega : ¬ f i = x)]
            rw [hz]
          · rw [ite_eq_right hfi, ih (by omega)]
      exact (h1 N (hN i hi hQ)).symm
    · rw [ite_eq_right hQ]
      exact (sumBelow_eq_zero (fun x _ => by
        simp only [Nat.zero_mul])).symm
  rw [sumBelow_congr hinner, sumBelow_swap]
  apply sumBelow_mono
  intro x _
  by_cases hPx : P x = true
  · rw [ite_eq_left hPx]
    -- ∑_i [Q i]·[f i = x] ≤ 1 by injectivity on the support
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      show sumBelow (fun i => (if Q i = true then 1 else 0)
            * (if f i = x then 1 else 0)) n
          + (if Q n = true then 1 else 0) * (if f n = x then 1 else 0) ≤ 1
      by_cases hn : Q n = true ∧ f n = x
      · rw [ite_eq_left hn.1, ite_eq_left hn.2]
        have hz : sumBelow (fun i => (if Q i = true then 1 else 0)
              * (if f i = x then 1 else 0)) n = 0 := by
          apply sumBelow_eq_zero
          intro i hi
          by_cases hQi : Q i = true
          · rw [ite_eq_right (show ¬ f i = x from by
              intro hfx
              have : i = n := hinj i n (by omega) (by omega) hQi hn.1
                (by rw [hfx, hn.2])
              omega)]
            simp
          · rw [ite_eq_right hQi]
            simp
        rw [hz]
        omega
      · have hterm : (if Q n = true then 1 else 0)
            * (if f n = x then 1 else 0) = 0 := by
          by_cases hQn : Q n = true
          · rw [ite_eq_right (show ¬ f n = x from fun hfx => hn ⟨hQn, hfx⟩)]
            simp
          · rw [ite_eq_right hQn]
            simp
        rw [hterm, Nat.add_zero]
        exact ih (fun i j hi hj hQi hQj hEq =>
            hinj i j (by omega) (by omega) hQi hQj hEq)
          (fun i hi hQi => hN i (by omega) hQi)
          (fun i hi hQi => hP i (by omega) hQi)
          (fun i hi => hinner i (by omega))
  · rw [ite_eq_right hPx]
    apply Nat.le_of_eq
    apply sumBelow_eq_zero
    intro i hi
    by_cases hQi : Q i = true
    · rw [ite_eq_right (show ¬ f i = x from by
        intro hfx
        rw [← hfx] at hPx
        exact hPx (hP i hi hQi))]
      simp
    · rw [ite_eq_right hQi]
      simp

/-- Step 4, block form: surviving ray parameters `t < T` whose source
`x = n0 + s·t` lies in the dyadic block `2^J ≤ 2x`, `x < 2^J`
inject into `{x < 2^J : oddCount J x ≥ 3J/5}`, so their count is at
most `tailCnt J (3J/5)`, and the integer tail bound applies. -/
theorem lt_pow_log2_succ {x : Nat} (hx : 0 < x) :
    x < 2 ^ (Nat.log2 x + 1) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : 2 ≤ x
    · have hdef : Nat.log2 x = Nat.log2 (x / 2) + 1 := by
        rw [Nat.log2_def]
        simp [h]
      rw [hdef]
      have hlt := ih (x / 2) (by omega) (by omega)
      have hpow : (2 : Nat) ^ (Nat.log2 (x / 2) + 1 + 1)
          = 2 * 2 ^ (Nat.log2 (x / 2) + 1) := by
        rw [Nat.pow_succ']
      rw [hpow]
      omega
    · have hx1 : x = 1 := by omega
      subst hx1
      decide

theorem block_count_le (n0 s J T : Nat) (hs : 0 < s) :
    sumBelow (fun t => if (survives (n0 + s * t)
        && decide (n0 + s * t < 2 ^ J)
        && decide (2 ^ J ≤ 2 * (n0 + s * t))) = true then 1 else 0) T
      ≤ tailCnt J (3 * J / 5) := by
  unfold tailCnt
  refine Nat.le_trans (count_le_of_inj
    (Q := fun t => survives (n0 + s * t)
      && decide (n0 + s * t < 2 ^ J)
      && decide (2 ^ J ≤ 2 * (n0 + s * t)))
    (P := fun x => decide (3 * J / 5 ≤ oddCount J x))
    (f := fun t => n0 + s * t) (n := T) (N := 2 ^ J) ?_ ?_ ?_) ?_
  · intro i j _ _ _ _ hEq
    have : s * i = s * j := by omega
    exact Nat.eq_of_mul_eq_mul_left hs this
  · intro i _ hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    exact hi.1.2
  · intro i _ hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨⟨hsurv, _⟩, hblock⟩ := hi
    -- x ≤ run J x: survival checks j = J provided J < log2 x + 2;
    -- from 2^J ≤ 2x and x < 2^J we get log2 x = J - 1 or J = 0 case.
    by_cases hJ : J = 0
    · subst hJ
      simp
    · have hxpos : 0 < n0 + s * i := by
        by_cases hc : 0 < n0 + s * i
        · exact hc
        exfalso
        have hx0 : n0 + s * i = 0 := by omega
        rw [hx0] at hblock
        have : (2 : Nat) ^ J ≤ 0 := by omega
        have := Nat.pow_pos (show (0 : Nat) < 2 by decide) (n := J)
        omega
      have hlog : J ≤ Nat.log2 (n0 + s * i) + 1 := by
        by_cases hc : J ≤ Nat.log2 (n0 + s * i) + 1
        · exact hc
        exfalso
        have hupper := lt_pow_log2_succ hxpos
        have hpow : (2 : Nat) ^ (Nat.log2 (n0 + s * i) + 2) ≤ 2 ^ J :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have hpow2 : (2 : Nat) ^ (Nat.log2 (n0 + s * i) + 2)
            = 2 * 2 ^ (Nat.log2 (n0 + s * i) + 1) := by
          rw [show Nat.log2 (n0 + s * i) + 2
              = (Nat.log2 (n0 + s * i) + 1) + 1 by omega, Nat.pow_succ']
        omega
      have hrun : n0 + s * i ≤ run J (n0 + s * i) := by
        have hdrop : dropsFrom (Nat.log2 (n0 + s * i) + 2)
            (n0 + s * i) (n0 + s * i) = false := by
          unfold survives at hsurv
          simp at hsurv
          exact hsurv
        have hnd := not_drop_of_dropsFrom_false hdrop (by omega :
          J < Nat.log2 (n0 + s * i) + 2)
        have hpos : 0 < run J (n0 + s * i) := run_pos hxpos
        omega
      have hforce := forcing hblock hrun
      have hge := oddCount_ge_of_forcing hforce
      simp only [decide_eq_true_eq]
      exact hge

  · apply Nat.le_of_eq
    apply sumBelow_congr
    intro x _
    by_cases hx : 3 * J / 5 ≤ oddCount J x
    · rw [ite_eq_left (by simp [hx]), ite_eq_left hx]
    · rw [ite_eq_right (by simp [hx]), ite_eq_right hx]

theorem block_weighted_bound (n0 s J T : Nat) (hs : 0 < s) :
    3 ^ (3 * J / 5) * 2 ^ (J - 3 * J / 5)
        * sumBelow (fun t => if (survives (n0 + s * t)
            && decide (n0 + s * t < 2 ^ J)
            && decide (2 ^ J ≤ 2 * (n0 + s * t))) = true then 1 else 0) T
      ≤ 5 ^ J :=
  Nat.le_trans (Nat.mul_le_mul_left _ (block_count_le n0 s J T hs))
    (block_tail_bound J)

#print axioms shift_odd_multiple
#print axioms cnt_eq_binom
#print axioms weighted_eq
#print axioms tail_bound
#print axioms oddCount_ge_of_forcing
#print axioms block_tail_bound
#print axioms count_le_of_inj
#print axioms block_count_le
#print axioms block_weighted_bound

end LemmaD
