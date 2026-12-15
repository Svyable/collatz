import Init

/-! # Lemma D core: odd-count forcing for surviving sources

Core-only Lean (no Mathlib), Lean 4.35.0-rc2. This file proves the
scalar/combinatorial heart of Lemma D (`S` has density zero, hence is
not periodic; see `OVERNIGHT6.md` for the complete written proof):

* `formula`: `2^j * run j x = 3^(oddCount j x) * x + e` with
  `e < 3^(oddCount j x) * 2^j` (gap G2 of the earlier sketch).
* `forcing`: if `2^J ≤ 2 * x` (i.e. `x ≥ 2^(J-1)`) and
  `run J x ≥ x`, then `2^J < 3^(oddCount J x + 1)`: survival forces
  the first-`J` parity vector to contain more than
  `J * log 2 / log 3 - 1` ones.
* `survives_forcing`: the same conclusion from `survives x = true`
  with `J = Nat.log2 x + 1` (the bit-length horizon).

The parity-vector bijection, frozen-prefix restriction, binomial tail,
and block summation are proved in writing in `OVERNIGHT6.md`; they are
not formalized here and no such claim is made.
-/

namespace LemmaD

/-- The shortcut Collatz map. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Iterate `T`. -/
def run : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => run k (T n)

/-- Number of odd terms among the first `j` iterates `x, T x, …`. -/
def oddCount : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => (if n % 2 = 1 then 1 else 0) + oddCount k (T n)

theorem T_pos {n : Nat} (hn : 0 < n) : 0 < T n := by
  unfold T
  split
  · omega
  · omega

theorem run_pos {j n : Nat} (hn : 0 < n) : 0 < run j n := by
  induction j generalizing n with
  | zero => exact hn
  | succ k ih => exact ih (T_pos hn)

/-- Gap G2: the affine formula for the shortcut iterate, with the
error term bounded by `3^o * 2^j`, `o` the odd count. -/
theorem formula (j x : Nat) :
    ∃ e, e < 3 ^ (oddCount j x) * 2 ^ j ∧
      2 ^ j * run j x = 3 ^ (oddCount j x) * x + e := by
  induction j generalizing x with
  | zero =>
    exact ⟨0, by simp [oddCount], by simp [run, oddCount]⟩
  | succ k ih =>
    obtain ⟨e, he, hform⟩ := ih (T x)
    by_cases hx : x % 2 = 0
    · -- Even step: odd count unchanged, `e ↦ 2e`.
      have hTx : T x = x / 2 := by simp [T, hx]
      have hoc : oddCount (k + 1) x = oddCount k (T x) := by
        show (if x % 2 = 1 then 1 else 0) + oddCount k (T x) = oddCount k (T x)
        simp [show ¬ x % 2 = 1 by omega]
      refine ⟨2 * e, ?_, ?_⟩
      · rw [hoc]
        have h1 : 2 * e < 2 * (3 ^ (oddCount k (T x)) * 2 ^ k) := by omega
        have h2 : 2 * (3 ^ (oddCount k (T x)) * 2 ^ k)
            = 3 ^ (oddCount k (T x)) * 2 ^ (k + 1) := by
          rw [Nat.pow_succ', Nat.mul_comm (3 ^ (oddCount k (T x))) (2 * 2 ^ k),
            Nat.mul_assoc, Nat.mul_comm (2 ^ k) (3 ^ (oddCount k (T x)))]
        omega
      · rw [hoc]
        show 2 ^ (k + 1) * run k (T x) = 3 ^ (oddCount k (T x)) * x + 2 * e
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'
        rw [hpow]
        have h3 : 2 * 2 ^ k * run k (T x) = 2 * (2 ^ k * run k (T x)) := by
          rw [Nat.mul_assoc]
        rw [h3, hform]
        have hTx2 : 2 * T x = x := by rw [hTx]; omega
        have h4 : 2 * (3 ^ (oddCount k (T x)) * T x + e)
            = 3 ^ (oddCount k (T x)) * (2 * T x) + 2 * e := by
          rw [Nat.mul_add, Nat.mul_comm (3 ^ (oddCount k (T x))) (2 * T x),
            Nat.mul_assoc, Nat.mul_comm (T x) (3 ^ (oddCount k (T x)))]
        rw [h4, hTx2]
    · -- Odd step: odd count increases by one, `e ↦ 3^o + 2e`.
      have hx1 : x % 2 = 1 := by omega
      have hTx : T x = (3 * x + 1) / 2 := by simp [T, hx]
      have hoc : oddCount (k + 1) x = oddCount k (T x) + 1 := by
        show (if x % 2 = 1 then 1 else 0) + oddCount k (T x)
            = oddCount k (T x) + 1
        simp [hx1]
        omega
      refine ⟨3 ^ (oddCount k (T x)) + 2 * e, ?_, ?_⟩
      · rw [hoc, Nat.pow_succ', Nat.pow_succ']
        have hpos : 0 < 3 ^ (oddCount k (T x)) := Nat.pow_pos (n := oddCount k (T x)) (by decide)
        have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        -- atoms: A = 3^o, B = 2^k; he : e < A * B
        have hAB : 3 ^ (oddCount k (T x)) ≤ 3 ^ (oddCount k (T x)) * 2 ^ k :=
          Nat.le_mul_of_pos_right _ (by omega)
        have hprod : (3 * 3 ^ (oddCount k (T x))) * (2 * 2 ^ k)
            = 6 * (3 ^ (oddCount k (T x)) * 2 ^ k) := by
          rw [Nat.mul_comm (3 * 3 ^ (oddCount k (T x))) (2 * 2 ^ k),
            Nat.mul_assoc, Nat.mul_comm (2 ^ k) (3 * 3 ^ (oddCount k (T x))),
            ← Nat.mul_assoc, ← Nat.mul_assoc, show 2 * 3 = 6 from rfl,
            Nat.mul_assoc]
        omega
      · rw [hoc, Nat.pow_succ', Nat.pow_succ']
        show 2 * 2 ^ k * run k (T x)
            = 3 * 3 ^ (oddCount k (T x)) * x
              + (3 ^ (oddCount k (T x)) + 2 * e)
        have h3 : 2 * 2 ^ k * run k (T x) = 2 * (2 ^ k * run k (T x)) := by
          rw [Nat.mul_assoc]
        rw [h3, hform]
        have hTx2 : 2 * T x = 3 * x + 1 := by rw [hTx]; omega
        have h4 : 2 * (3 ^ (oddCount k (T x)) * T x + e)
            = 3 ^ (oddCount k (T x)) * (2 * T x) + 2 * e := by
          rw [Nat.mul_add, Nat.mul_comm (3 ^ (oddCount k (T x))) (2 * T x),
            Nat.mul_assoc, Nat.mul_comm (T x) (3 ^ (oddCount k (T x)))]
        rw [h4, hTx2]
        have h5 : 3 ^ (oddCount k (T x)) * (3 * x + 1)
            = 3 * 3 ^ (oddCount k (T x)) * x + 3 ^ (oddCount k (T x)) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (3 ^ (oddCount k (T x))) (3 * x),
            Nat.mul_assoc, Nat.mul_comm x (3 ^ (oddCount k (T x))), Nat.mul_assoc]
        rw [h5]
        omega

/-- Scalar forcing: survival at horizon `J` (with `x ≥ 2^(J-1)`,
stated as `2^J ≤ 2 * x`) forces `2^J < 3^(o+1)`, `o` the odd count. -/
theorem forcing {J x : Nat} (hx : 2 ^ J ≤ 2 * x)
    (hrun : x ≤ run J x) :
    2 ^ J < 3 ^ (oddCount J x + 1) := by
  obtain ⟨e, he, hform⟩ := formula J x
  rcases Nat.lt_or_ge (2 ^ J) (3 ^ (oddCount J x + 1)) with hlt | hcon
  · exact hlt
  · exfalso
    -- A = 2^J, B = 3^o; hcon : 3^(o+1) ≤ A, i.e. 3 * B ≤ A
    rw [Nat.pow_succ'] at hcon
    have hAx : 2 ^ J * x ≤ 3 ^ (oddCount J x) * x + e := by
      rw [← hform]
      exact Nat.mul_le_mul_left _ hrun
    have h1 : 3 * (3 ^ (oddCount J x) * 2 ^ J) ≤ 2 ^ J * 2 ^ J := by
      have := Nat.mul_le_mul_right (2 ^ J) hcon
      -- (3 * B) * A ≤ A * A; rearrange to 3 * (B * A)
      have h2 : 3 * (3 ^ (oddCount J x) * 2 ^ J)
          = 3 * 3 ^ (oddCount J x) * 2 ^ J := by
        rw [Nat.mul_assoc]
      rw [h2]
      exact this
    have h3 : 2 ^ J * 2 ^ J ≤ 2 * (2 ^ J * x) := by
      have := Nat.mul_le_mul_left (2 ^ J) hx
      have h2 : 2 ^ J * (2 * x) = 2 * (2 ^ J * x) := by
        rw [Nat.mul_comm (2 ^ J) (2 * x), Nat.mul_assoc,
          Nat.mul_comm x (2 ^ J)]
      rw [h2] at this
      exact this
    have h4 : 3 * (3 ^ (oddCount J x) * x) ≤ 2 ^ J * x := by
      have := Nat.mul_le_mul_right x hcon
      have h2 : 3 * (3 ^ (oddCount J x) * x)
          = 3 * 3 ^ (oddCount J x) * x := by
        rw [Nat.mul_assoc]
      rw [h2]
      exact this
    omega

/-- `dropsFrom fuel n x`: does the orbit of `x` drop into `(0, n)`
within `fuel` checks? (Same definition as the certificate machinery.) -/
def dropsFrom : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | (k + 1), n, x => (0 < x && x < n) || dropsFrom k n (T x)

/-- A source survives iff its orbit does not drop below it within the
bit-length horizon (`Nat.log2 n + 2` checks). -/
def survives (n : Nat) : Bool := !dropsFrom (Nat.log2 n + 2) n n

theorem not_drop_of_dropsFrom_false {fuel n x j : Nat}
    (h : dropsFrom fuel n x = false) (hj : j < fuel) :
    ¬ (0 < run j x ∧ run j x < n) := by
  induction fuel generalizing x j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero =>
      intro hdrop
      change 0 < x ∧ x < n at hdrop
      simp only [dropsFrom, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at h
      rcases h.1 with h1 | h1 <;> simp at h1 <;> omega
    | succ j =>
      intro hdrop
      simp only [dropsFrom, Bool.or_eq_false_iff] at h
      exact ih h.2 (by omega) hdrop

theorem pow_log2_le {x : Nat} (hx : 0 < x) : 2 ^ (Nat.log2 x) ≤ x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : 2 ≤ x
    · have hdef : Nat.log2 x = Nat.log2 (x / 2) + 1 := by
        rw [Nat.log2_def]
        simp [h]
      rw [hdef, Nat.pow_succ']
      have := ih (x / 2) (by omega) (by omega)
      omega
    · have hx1 : x = 1 := by omega
      subst hx1
      decide

/-- Survival forces a high odd count at the bit-length horizon:
`2^(log2 x + 1) < 3^(oddCount (log2 x + 1) x + 1)`. -/
theorem survives_forcing {x : Nat} (hx : 0 < x)
    (hs : survives x = true) :
    2 ^ (Nat.log2 x + 1) < 3 ^ (oddCount (Nat.log2 x + 1) x + 1) := by
  have hdrop : dropsFrom (Nat.log2 x + 2) x x = false := by
    unfold survives at hs
    simp at hs
    exact hs
  have hrun : x ≤ run (Nat.log2 x + 1) x := by
    have hpos : 0 < run (Nat.log2 x + 1) x := run_pos hx
    have hnd := not_drop_of_dropsFrom_false hdrop (by omega :
      Nat.log2 x + 1 < Nat.log2 x + 2)
    omega
  apply forcing _ hrun
  rw [Nat.pow_succ']
  have := pow_log2_le hx
  omega

#print axioms formula
#print axioms forcing
#print axioms survives_forcing

end LemmaD
