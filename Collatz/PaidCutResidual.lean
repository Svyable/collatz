import Collatz.PaidConnectivity

/-!
# The mod-32 paid cut: exact residual classes and the borrow wall

Rank is the identity, so a *strictly paid crossing* of the cut
`{m | m < n}` in `k` shortcut steps is `collatzStep^[k] n < n`.
Equality (`collatzStep^[k] n = n`) is unpaid: it does not cross the cut,
matching the strict rank inequality in `PaidConnectivity.Paid`.

Exact dichotomy at modulus 32 with five steps of lookahead
(`mod32_paid_cut_dichotomy`):

* if `n % 32 ∈ {7, 15, 27, 31}`, every one of the first five iterates is
  strictly above `n` — the cut separates the whole determined prefix
  from any descent, equality included;
* otherwise (`n > 1`), some iterate within five steps is strictly below
  `n` — a strictly paid crossing exists.

So `{7, 15, 27, 31}` is *exactly* the residual set at this modulus and
lookahead; no class can be added or removed (the checker
`scripts/paid_cut_residual_check.py` rejects both mutations).

Borrow wall (`no_uniform_borrow`): borrowing more steps uniformly does
not cross the whole obstructed family. For `n = 2^m - 1`,
`collatzStep^[j] n = 3^j * 2^(m-j) - 1 > n` for all `1 ≤ j < m`, so any
fixed lookahead bound `K` (in particular `K = 10`) is defeated by
`m = K + 2`. A crossing rule for the whole family must therefore use
depth depending on `n` (unbounded borrow) or a different rank whose
descent is visible on the residual classes. This file proves neither
existence claim; it pins the exact wall. No Collatz termination claim.
-/

namespace Collatz.PaidCutResidual

/-- A strictly paid crossing of the identity-rank cut in `k` steps.
Equality is not a crossing. -/
def PaidCrossing (n k : ℕ) : Prop := collatzStep^[k] n < n

theorem equality_not_paidCrossing {n k : ℕ} (h : collatzStep^[k] n = n) :
    ¬ PaidCrossing n k := by
  unfold PaidCrossing; omega

/-- Equality of ranks is unpaid in the paid-gate graph: the gate
predicate demands a strict rank drop. -/
theorem equality_unpaid {admitted : ℕ → Prop} {rank : ℕ → ℕ} {B x y : ℕ}
    (h : rank x = rank B) :
    ¬ PaidConnectivity.Paid admitted rank B x y := by
  rintro ⟨-, -, hr, -⟩
  omega


/-- Residual classes: the first five iterates stay strictly above the
start, so there is no strictly paid crossing (and no equality) within
five steps. -/
theorem residual_no_crossing_le_five {n : ℕ}
    (hr : n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31)
    {k : ℕ} (hk1 : 1 ≤ k) (hk5 : k ≤ 5) :
    n < collatzStep^[k] n := by
  obtain ⟨t, ht⟩ : ∃ t, n = 32 * t + n % 32 := ⟨n / 32, by omega⟩
  rcases hr with hr | hr | hr | hr <;> rw [ht, hr]
  · -- r = 7
    have s1 : collatzStep (32 * t + 7) = 48 * t + 11 := by
      unfold collatzStep; split <;> omega
    have s2 : collatzStep (48 * t + 11) = 72 * t + 17 := by
      unfold collatzStep; split <;> omega
    have s3 : collatzStep (72 * t + 17) = 108 * t + 26 := by
      unfold collatzStep; split <;> omega
    have s4 : collatzStep (108 * t + 26) = 54 * t + 13 := by
      unfold collatzStep; split <;> omega
    have s5 : collatzStep (54 * t + 13) = 81 * t + 20 := by
      unfold collatzStep; split <;> omega
    interval_cases k
    · show 32 * t + 7 < collatzStep (32 * t + 7)
      rw [s1]; omega
    · show 32 * t + 7 < collatzStep (collatzStep (32 * t + 7))
      rw [s1, s2]; omega
    · show 32 * t + 7 < collatzStep (collatzStep (collatzStep (32 * t + 7)))
      rw [s1, s2, s3]; omega
    · show 32 * t + 7 < collatzStep (collatzStep (collatzStep (collatzStep (32 * t + 7))))
      rw [s1, s2, s3, s4]; omega
    · show 32 * t + 7 < collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (32 * t + 7)))))
      rw [s1, s2, s3, s4, s5]; omega
  · -- r = 15
    have s1 : collatzStep (32 * t + 15) = 48 * t + 23 := by
      unfold collatzStep; split <;> omega
    have s2 : collatzStep (48 * t + 23) = 72 * t + 35 := by
      unfold collatzStep; split <;> omega
    have s3 : collatzStep (72 * t + 35) = 108 * t + 53 := by
      unfold collatzStep; split <;> omega
    have s4 : collatzStep (108 * t + 53) = 162 * t + 80 := by
      unfold collatzStep; split <;> omega
    have s5 : collatzStep (162 * t + 80) = 81 * t + 40 := by
      unfold collatzStep; split <;> omega
    interval_cases k
    · show 32 * t + 15 < collatzStep (32 * t + 15)
      rw [s1]; omega
    · show 32 * t + 15 < collatzStep (collatzStep (32 * t + 15))
      rw [s1, s2]; omega
    · show 32 * t + 15 < collatzStep (collatzStep (collatzStep (32 * t + 15)))
      rw [s1, s2, s3]; omega
    · show 32 * t + 15 < collatzStep (collatzStep (collatzStep (collatzStep (32 * t + 15))))
      rw [s1, s2, s3, s4]; omega
    · show 32 * t + 15 < collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (32 * t + 15)))))
      rw [s1, s2, s3, s4, s5]; omega
  · -- r = 27
    have s1 : collatzStep (32 * t + 27) = 48 * t + 41 := by
      unfold collatzStep; split <;> omega
    have s2 : collatzStep (48 * t + 41) = 72 * t + 62 := by
      unfold collatzStep; split <;> omega
    have s3 : collatzStep (72 * t + 62) = 36 * t + 31 := by
      unfold collatzStep; split <;> omega
    have s4 : collatzStep (36 * t + 31) = 54 * t + 47 := by
      unfold collatzStep; split <;> omega
    have s5 : collatzStep (54 * t + 47) = 81 * t + 71 := by
      unfold collatzStep; split <;> omega
    interval_cases k
    · show 32 * t + 27 < collatzStep (32 * t + 27)
      rw [s1]; omega
    · show 32 * t + 27 < collatzStep (collatzStep (32 * t + 27))
      rw [s1, s2]; omega
    · show 32 * t + 27 < collatzStep (collatzStep (collatzStep (32 * t + 27)))
      rw [s1, s2, s3]; omega
    · show 32 * t + 27 < collatzStep (collatzStep (collatzStep (collatzStep (32 * t + 27))))
      rw [s1, s2, s3, s4]; omega
    · show 32 * t + 27 < collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (32 * t + 27)))))
      rw [s1, s2, s3, s4, s5]; omega
  · -- r = 31
    have s1 : collatzStep (32 * t + 31) = 48 * t + 47 := by
      unfold collatzStep; split <;> omega
    have s2 : collatzStep (48 * t + 47) = 72 * t + 71 := by
      unfold collatzStep; split <;> omega
    have s3 : collatzStep (72 * t + 71) = 108 * t + 107 := by
      unfold collatzStep; split <;> omega
    have s4 : collatzStep (108 * t + 107) = 162 * t + 161 := by
      unfold collatzStep; split <;> omega
    have s5 : collatzStep (162 * t + 161) = 243 * t + 242 := by
      unfold collatzStep; split <;> omega
    interval_cases k
    · show 32 * t + 31 < collatzStep (32 * t + 31)
      rw [s1]; omega
    · show 32 * t + 31 < collatzStep (collatzStep (32 * t + 31))
      rw [s1, s2]; omega
    · show 32 * t + 31 < collatzStep (collatzStep (collatzStep (32 * t + 31)))
      rw [s1, s2, s3]; omega
    · show 32 * t + 31 < collatzStep (collatzStep (collatzStep (collatzStep (32 * t + 31))))
      rw [s1, s2, s3, s4]; omega
    · show 32 * t + 31 < collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (32 * t + 31)))))
      rw [s1, s2, s3, s4, s5]; omega

/-- Non-residual classes: a strictly paid crossing exists within five
steps. The hypothesis `1 < n` is sharp: `collatzStep^[2] 1 = 1` is
equality, hence unpaid. -/
theorem nonresidual_crossing_le_five {n : ℕ} (hn : 1 < n)
    (hr : ¬ (n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31)) :
    ∃ k, 1 ≤ k ∧ k ≤ 5 ∧ PaidCrossing n k := by
  obtain ⟨t, ht⟩ : ∃ t, n = 32 * t + n % 32 := ⟨n / 32, by omega⟩
  have hcases : n % 32 = 0 ∨ n % 32 = 1 ∨ n % 32 = 2 ∨ n % 32 = 3 ∨
      n % 32 = 4 ∨ n % 32 = 5 ∨ n % 32 = 6 ∨ n % 32 = 7 ∨ n % 32 = 8 ∨
      n % 32 = 9 ∨ n % 32 = 10 ∨ n % 32 = 11 ∨ n % 32 = 12 ∨ n % 32 = 13 ∨
      n % 32 = 14 ∨ n % 32 = 15 ∨ n % 32 = 16 ∨ n % 32 = 17 ∨ n % 32 = 18 ∨
      n % 32 = 19 ∨ n % 32 = 20 ∨ n % 32 = 21 ∨ n % 32 = 22 ∨ n % 32 = 23 ∨
      n % 32 = 24 ∨ n % 32 = 25 ∨ n % 32 = 26 ∨ n % 32 = 27 ∨ n % 32 = 28 ∨
      n % 32 = 29 ∨ n % 32 = 30 ∨ n % 32 = 31 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    rw [ht, h] at hn ⊢
  · -- r = 0, crossing at k = 1: 16 * t < 32 * t
    refine ⟨1, by norm_num, by norm_num, ?_⟩
    have s1 : collatzStep (32 * t) = 16 * t := by
      unfold collatzStep; split <;> omega
    show collatzStep (32 * t) < 32 * t
    rw [s1]; omega
  · -- r = 1, crossing at k = 2: 24 * t + 1 < 32 * t + 1
    refine ⟨2, by norm_num, by norm_num, ?_⟩
    have s1 : collatzStep (32 * t + 1) = 48 * t + 2 := by
      unfold collatzStep; split <;> omega
    have s2 : collatzStep (48 * t + 2) = 24 * t + 1 := by
      unfold collatzStep; split <;> omega
    show collatzStep (collatzStep (32 * t + 1)) < 32 * t + 1
    rw [s1, s2]; omega
  · -- r = 2, crossing at k = 1: 16 * t + 1 < 32 * t + 2
    refine ⟨1, by norm_num, by norm_num, ?_⟩
    have s1 : collatzStep (32 * t + 2) = 16 * t + 1 := by
      unfold collatzStep; split <;> omega
    show collatzStep (32 * t + 2) < 32 * t + 2
    rw [s1]; omega
  · -- r = 3, crossing at k = 4: 18 * t + 2 < 32 * t + 3
    refine ⟨4, by norm_num, by norm_num, ?_⟩
    have s1 : collatzStep (32 * t + 3) = 48 * t + 5 := by
      unfold collatzStep; split <;> omega
    have s2 : collatzStep (48 * t + 5) = 72 * t + 8 := by
      unfold collatzStep; split <;> omega
    have s3 : collatzStep (72 * t + 8) = 36 * t + 4 := by
      unfold collatzStep; split <;> omega
    have s4 : collatzStep (36 * t + 4) = 18 * t + 2 := by
      unfold collatzStep; split <;> omega
    show collatzStep (collatzStep (collatzStep (collatzStep (32 * t + 3)))) < 32 * t + 3
    rw [s1, s2, s3, s4]; omega
  · -- r = 4, crossing at k = 1: 16 * t + 2 < 32 * t + 4
    refine ⟨1, by norm_num, by norm_num, ?_⟩
    have s1 : collatzStep (32 * t + 4) = 16 * t + 2 := by
      unfold collatzStep; split <;> omega
    show collatzStep (32 * t + 4) < 32 * t + 4
    rw [s1]; omega
  · -- r = 5, crossing at k = 2: 24 * t + 4 < 32 * t + 5
    refine ⟨2, by norm_num, by norm_num, ?_⟩
    have s1 : collatzStep (32 * t + 5) = 48 * t + 8 := by
      unfold collatzStep; split <;> omega
    have s2 : collatzStep (48 * t + 8) = 24 * t + 4 := by
      unfold collatzStep; split <;> omega
    show collatzStep (collatzStep (32 * t + 5)) < 32 * t + 5
    rw [s1, s2]; omega
  · -- r = 6, crossing at k = 1: 16 * t + 3 < 32 * t + 6
    refine ⟨1, by norm_num, by norm_num, ?_⟩
    have s1 : collatzStep (32 * t + 6) = 16 * t + 3 := by
      unfold collatzStep; split <;> omega
    show collatzStep (32 * t + 6) < 32 * t + 6
    rw [s1]; omega
  · exact absurd (by omega : n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31) hr
  · -- r = 8, crossing at k = 1: 16 * t + 4 < 32 * t + 8
    refine ⟨1, by norm_num, by norm_num, ?_⟩
    have s1 : collatzStep (32 * t + 8) = 16 * t + 4 := by
      unfold collatzStep; split <;> omega
    show collatzStep (32 * t + 8) < 32 * t + 8
    rw [s1]; omega
  · -- r = 9, crossing at k = 2: 24 * t + 7 < 32 * t + 9
    refine ⟨2, by norm_num, by norm_num, ?_⟩
    have s1 : collatzStep (32 * t + 9) = 48 * t + 14 := by
      unfold collatzStep; split <;> omega
    have s2 : collatzStep (48 * t + 14) = 24 * t + 7 := by
      unfold collatzStep; split <;> omega
    show collatzStep (collatzStep (32 * t + 9)) < 32 * t + 9
    rw [s1, s2]; omega
  · -- r = 10, crossing at k = 1: 16 * t + 5 < 32 * t + 10
    refine ⟨1, by norm_num, by norm_num, ?_⟩
    have s1 : collatzStep (32 * t + 10) = 16 * t + 5 := by
      unfold collatzStep; split <;> omega
    show collatzStep (32 * t + 10) < 32 * t + 10
    rw [s1]; omega
  · -- r = 11, crossing at k = 5: 27 * t + 10 < 32 * t + 11
    refine ⟨5, by norm_num, by norm_num, ?_⟩
    have s1 : collatzStep (32 * t + 11) = 48 * t + 17 := by
      unfold collatzStep; split <;> omega
    have s2 : collatzStep (48 * t + 17) = 72 * t + 26 := by
      unfold collatzStep; split <;> omega
    have s3 : collatzStep (72 * t + 26) = 36 * t + 13 := by
      unfold collatzStep; split <;> omega
    have s4 : collatzStep (36 * t + 13) = 54 * t + 20 := by
      unfold collatzStep; split <;> omega
    have s5 : collatzStep (54 * t + 20) = 27 * t + 10 := by
      unfold collatzStep; split <;> omega
    show collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (32 * t + 11))))) < 32 * t + 11
    rw [s1, s2, s3, s4, s5]; omega
  · -- r = 12, crossing at k = 1: 16 * t + 6 < 32 * t + 12
    refine ⟨1, by norm_num, by norm_num, ?_⟩
    have s1 : collatzStep (32 * t + 12) = 16 * t + 6 := by
      unfold collatzStep; split <;> omega
    show collatzStep (32 * t + 12) < 32 * t + 12
    rw [s1]; omega
  · -- r = 13, crossing at k = 2: 24 * t + 10 < 32 * t + 13
    refine ⟨2, by norm_num, by norm_num, ?_⟩
    have s1 : collatzStep (32 * t + 13) = 48 * t + 20 := by
      unfold collatzStep; split <;> omega
    have s2 : collatzStep (48 * t + 20) = 24 * t + 10 := by
      unfold collatzStep; split <;> omega
    show collatzStep (collatzStep (32 * t + 13)) < 32 * t + 13
    rw [s1, s2]; omega
  · -- r = 14, crossing at k = 1: 16 * t + 7 < 32 * t + 14
    refine ⟨1, by norm_num, by norm_num, ?_⟩
    have s1 : collatzStep (32 * t + 14) = 16 * t + 7 := by
      unfold collatzStep; split <;> omega
    show collatzStep (32 * t + 14) < 32 * t + 14
    rw [s1]; omega
  · exact absurd (by omega : n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31) hr
  · -- r = 16, crossing at k = 1: 16 * t + 8 < 32 * t + 16
    refine ⟨1, by norm_num, by norm_num, ?_⟩
    have s1 : collatzStep (32 * t + 16) = 16 * t + 8 := by
      unfold collatzStep; split <;> omega
    show collatzStep (32 * t + 16) < 32 * t + 16
    rw [s1]; omega
  · -- r = 17, crossing at k = 2: 24 * t + 13 < 32 * t + 17
    refine ⟨2, by norm_num, by norm_num, ?_⟩
    have s1 : collatzStep (32 * t + 17) = 48 * t + 26 := by
      unfold collatzStep; split <;> omega
    have s2 : collatzStep (48 * t + 26) = 24 * t + 13 := by
      unfold collatzStep; split <;> omega
    show collatzStep (collatzStep (32 * t + 17)) < 32 * t + 17
    rw [s1, s2]; omega
  · -- r = 18, crossing at k = 1: 16 * t + 9 < 32 * t + 18
    refine ⟨1, by norm_num, by norm_num, ?_⟩
    have s1 : collatzStep (32 * t + 18) = 16 * t + 9 := by
      unfold collatzStep; split <;> omega
    show collatzStep (32 * t + 18) < 32 * t + 18
    rw [s1]; omega
  · -- r = 19, crossing at k = 4: 18 * t + 11 < 32 * t + 19
    refine ⟨4, by norm_num, by norm_num, ?_⟩
    have s1 : collatzStep (32 * t + 19) = 48 * t + 29 := by
      unfold collatzStep; split <;> omega
    have s2 : collatzStep (48 * t + 29) = 72 * t + 44 := by
      unfold collatzStep; split <;> omega
    have s3 : collatzStep (72 * t + 44) = 36 * t + 22 := by
      unfold collatzStep; split <;> omega
    have s4 : collatzStep (36 * t + 22) = 18 * t + 11 := by
      unfold collatzStep; split <;> omega
    show collatzStep (collatzStep (collatzStep (collatzStep (32 * t + 19)))) < 32 * t + 19
    rw [s1, s2, s3, s4]; omega
  · -- r = 20, crossing at k = 1: 16 * t + 10 < 32 * t + 20
    refine ⟨1, by norm_num, by norm_num, ?_⟩
    have s1 : collatzStep (32 * t + 20) = 16 * t + 10 := by
      unfold collatzStep; split <;> omega
    show collatzStep (32 * t + 20) < 32 * t + 20
    rw [s1]; omega
  · -- r = 21, crossing at k = 2: 24 * t + 16 < 32 * t + 21
    refine ⟨2, by norm_num, by norm_num, ?_⟩
    have s1 : collatzStep (32 * t + 21) = 48 * t + 32 := by
      unfold collatzStep; split <;> omega
    have s2 : collatzStep (48 * t + 32) = 24 * t + 16 := by
      unfold collatzStep; split <;> omega
    show collatzStep (collatzStep (32 * t + 21)) < 32 * t + 21
    rw [s1, s2]; omega
  · -- r = 22, crossing at k = 1: 16 * t + 11 < 32 * t + 22
    refine ⟨1, by norm_num, by norm_num, ?_⟩
    have s1 : collatzStep (32 * t + 22) = 16 * t + 11 := by
      unfold collatzStep; split <;> omega
    show collatzStep (32 * t + 22) < 32 * t + 22
    rw [s1]; omega
  · -- r = 23, crossing at k = 5: 27 * t + 20 < 32 * t + 23
    refine ⟨5, by norm_num, by norm_num, ?_⟩
    have s1 : collatzStep (32 * t + 23) = 48 * t + 35 := by
      unfold collatzStep; split <;> omega
    have s2 : collatzStep (48 * t + 35) = 72 * t + 53 := by
      unfold collatzStep; split <;> omega
    have s3 : collatzStep (72 * t + 53) = 108 * t + 80 := by
      unfold collatzStep; split <;> omega
    have s4 : collatzStep (108 * t + 80) = 54 * t + 40 := by
      unfold collatzStep; split <;> omega
    have s5 : collatzStep (54 * t + 40) = 27 * t + 20 := by
      unfold collatzStep; split <;> omega
    show collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (32 * t + 23))))) < 32 * t + 23
    rw [s1, s2, s3, s4, s5]; omega
  · -- r = 24, crossing at k = 1: 16 * t + 12 < 32 * t + 24
    refine ⟨1, by norm_num, by norm_num, ?_⟩
    have s1 : collatzStep (32 * t + 24) = 16 * t + 12 := by
      unfold collatzStep; split <;> omega
    show collatzStep (32 * t + 24) < 32 * t + 24
    rw [s1]; omega
  · -- r = 25, crossing at k = 2: 24 * t + 19 < 32 * t + 25
    refine ⟨2, by norm_num, by norm_num, ?_⟩
    have s1 : collatzStep (32 * t + 25) = 48 * t + 38 := by
      unfold collatzStep; split <;> omega
    have s2 : collatzStep (48 * t + 38) = 24 * t + 19 := by
      unfold collatzStep; split <;> omega
    show collatzStep (collatzStep (32 * t + 25)) < 32 * t + 25
    rw [s1, s2]; omega
  · -- r = 26, crossing at k = 1: 16 * t + 13 < 32 * t + 26
    refine ⟨1, by norm_num, by norm_num, ?_⟩
    have s1 : collatzStep (32 * t + 26) = 16 * t + 13 := by
      unfold collatzStep; split <;> omega
    show collatzStep (32 * t + 26) < 32 * t + 26
    rw [s1]; omega
  · exact absurd (by omega : n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31) hr
  · -- r = 28, crossing at k = 1: 16 * t + 14 < 32 * t + 28
    refine ⟨1, by norm_num, by norm_num, ?_⟩
    have s1 : collatzStep (32 * t + 28) = 16 * t + 14 := by
      unfold collatzStep; split <;> omega
    show collatzStep (32 * t + 28) < 32 * t + 28
    rw [s1]; omega
  · -- r = 29, crossing at k = 2: 24 * t + 22 < 32 * t + 29
    refine ⟨2, by norm_num, by norm_num, ?_⟩
    have s1 : collatzStep (32 * t + 29) = 48 * t + 44 := by
      unfold collatzStep; split <;> omega
    have s2 : collatzStep (48 * t + 44) = 24 * t + 22 := by
      unfold collatzStep; split <;> omega
    show collatzStep (collatzStep (32 * t + 29)) < 32 * t + 29
    rw [s1, s2]; omega
  · -- r = 30, crossing at k = 1: 16 * t + 15 < 32 * t + 30
    refine ⟨1, by norm_num, by norm_num, ?_⟩
    have s1 : collatzStep (32 * t + 30) = 16 * t + 15 := by
      unfold collatzStep; split <;> omega
    show collatzStep (32 * t + 30) < 32 * t + 30
    rw [s1]; omega
  · exact absurd (Or.inr (Or.inr (Or.inr h))) hr

/-- Exact mod-32 paid-cut dichotomy at five steps of lookahead. -/
theorem mod32_paid_cut_dichotomy {n : ℕ} (hn : 1 < n) :
    ((n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31) ∧
      ∀ k, 1 ≤ k → k ≤ 5 → ¬ PaidCrossing n k) ∨
    (∃ k, 1 ≤ k ∧ k ≤ 5 ∧ PaidCrossing n k) := by
  by_cases hr : n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31
  · exact Or.inl ⟨hr, fun k hk1 hk5 hcross => by
      have := residual_no_crossing_le_five hr hk1 hk5
      unfold PaidCrossing at hcross
      omega⟩
  · exact Or.inr (nonresidual_crossing_le_five hn hr)

/-- The climb formula for the obstructed family `2^m - 1`. -/
theorem climb_formula {m j : ℕ} (hj : j < m) :
    collatzStep^[j] (2 ^ m - 1) = 3 ^ j * 2 ^ (m - j) - 1 := by
  induction j with
  | zero =>
      simp
  | succ j ih =>
      have hjm : j < m := by omega
      have hstep : collatzStep (3 ^ j * 2 ^ (m - j) - 1)
          = 3 ^ (j + 1) * 2 ^ (m - (j + 1)) - 1 := by
        have h1 : 1 ≤ m - (j + 1) + 1 := by omega
        have hsplit : m - j = (m - (j + 1)) + 1 := by omega
        have hpos : 0 < 3 ^ j * 2 ^ (m - (j + 1)) := by positivity
        have hform : 3 ^ j * 2 ^ (m - j) - 1
            = 2 * (3 ^ j * 2 ^ (m - (j + 1)) - 1) + 1 := by
          rw [hsplit, pow_succ]
          have : 3 ^ j * (2 ^ (m - (j + 1)) * 2)
              = 2 * (3 ^ j * 2 ^ (m - (j + 1))) := by ring
          omega
        rw [hform]
        unfold collatzStep
        rw [if_neg (by omega)]
        have h3 : 3 ^ (j + 1) = 3 * 3 ^ j := by rw [pow_succ]; ring
        rw [h3]
        have hX : 3 * 3 ^ j * 2 ^ (m - (j + 1))
            = 3 * (3 ^ j * 2 ^ (m - (j + 1))) := by ring
        omega
      rw [Function.iterate_succ_apply', ih hjm, hstep]

/-- Borrow wall: for every lookahead bound `K` (in particular `K = 10`)
some member of the obstructed family has no strictly paid crossing
within `K` steps; indeed its first `K` iterates are all strictly above
the start. Uniform borrow cannot cross the whole family: the depth
must depend on `n`, or the rank must change. -/
theorem no_uniform_borrow (K : ℕ) :
    ∃ n, 1 < n ∧ ∀ k, 1 ≤ k → k ≤ K → n < collatzStep^[k] n := by
  refine ⟨2 ^ (K + 2) - 1, by
    have : 2 ^ 2 ≤ 2 ^ (K + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega, fun k hk1 hkK => ?_⟩
  rw [climb_formula (m := K + 2) (j := k) (by omega)]
  have h23 : (2 : ℕ) ^ k < 3 ^ k :=
    Nat.pow_lt_pow_left (by norm_num) (by omega)
  have hmul : 2 ^ k * 2 ^ (K + 2 - k) < 3 ^ k * 2 ^ (K + 2 - k) :=
    mul_lt_mul_of_pos_right h23 (by positivity)
  have hpow : 2 ^ k * 2 ^ (K + 2 - k) = 2 ^ (K + 2) := by
    rw [← pow_add]
    congr 1
    omega
  have hlt : 2 ^ (K + 2) < 3 ^ k * 2 ^ (K + 2 - k) := hpow ▸ hmul
  have hpos : 0 < 2 ^ (K + 2) := by positivity
  omega

/-- No bounded-lookahead identity-rank descent rule works for all
`n > 1`. -/
theorem bounded_borrow_insufficient :
    ¬ ∃ K, ∀ n, 1 < n → ∃ k, 1 ≤ k ∧ k ≤ K ∧ PaidCrossing n k := by
  rintro ⟨K, hK⟩
  obtain ⟨n, hn, hwall⟩ := no_uniform_borrow K
  obtain ⟨k, hk1, hkK, hcross⟩ := hK n hn
  have := hwall k hk1 hkK
  unfold PaidCrossing at hcross
  omega

#print axioms mod32_paid_cut_dichotomy
#print axioms no_uniform_borrow
#print axioms bounded_borrow_insufficient
#print axioms equality_unpaid

end Collatz.PaidCutResidual

