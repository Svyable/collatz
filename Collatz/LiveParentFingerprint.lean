import Collatz.Engine

/-! A finite collision test for the proposed row-and-difference fingerprint.
The two request rows are explicit arithmetic inputs; no upstream sparse-rank
or Residual11 adapter is claimed in this module. -/

namespace Collatz.LiveParentFingerprint

/-- The binary-length forward test used in the pinned request replay.
This predicate is a bounded test, not nontermination. -/
def sourceSurvives (n : ℕ) : Bool :=
  (List.range (Nat.size n)).all fun i =>
    let x := collatzStep^[i+1] n
    decide (x = 0 ∨ n ≤ x)

/-- Initial request row zero from the pinned replay. -/
def source0 (t : ℕ) : ℕ := 615 + 576*t
def parent0 (t : ℕ) : ℕ := 154 + 144*t

/-- The same row has four distinct parents whose sources survive the test. -/
theorem four_live_sources :
    sourceSurvives (source0 0) = true ∧
    sourceSurvives (source0 1) = true ∧
    sourceSurvives (source0 16) = true ∧
    sourceSurvives (source0 17) = true := by
  decide +kernel

/-- Difference alone, even within a known row, fails to identify the pair. -/
theorem repeated_difference :
    parent0 0 < parent0 1 ∧ parent0 1 < parent0 16 ∧
    parent0 16 < parent0 17 ∧
    parent0 16 - parent0 0 = parent0 17 - parent0 1 := by
  decide

/-- No reconstruction function can decode both live pairs from the same
row-local difference. This is only an obstruction to this particular code. -/
theorem no_difference_decoder :
    ¬ ∃ decode : ℕ → ℕ × ℕ,
      decode (parent0 16-parent0 0) = (parent0 0,parent0 16) ∧
      decode (parent0 17-parent0 1) = (parent0 1,parent0 17) := by
  rintro ⟨decode,h₁,h₂⟩
  rw [repeated_difference.2.2.2] at h₁
  have h := h₁.symm.trans h₂
  have he := congrArg Prod.fst h
  norm_num [parent0] at he

/-- For every affine parent row, the left cofactor and positive gap reconstruct
the two endpoints. This exact code has no asserted compression bound. -/
theorem reconstruct_affine (p d t h : ℕ) :
    (p+d*t, p+d*(t+h)) = (p+d*t, p+d*t+d*h) := by
  rw [Nat.mul_add, Nat.add_assoc]

#print axioms four_live_sources
#print axioms repeated_difference
#print axioms no_difference_decoder
#print axioms reconstruct_affine

end Collatz.LiveParentFingerprint
