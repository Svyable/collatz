import Collatz.PrincipiaShadow

/-! Rational negative shadow of canonical request rows 7869 and 4431.
The source survives its entire binary-length horizon. This does not
establish Residual11 incidence. Candidate formalization pending CI. -/

namespace Collatz.PrincipiaSparseShadow
open Collatz.PrincipiaShadow

private theorem cycle_lower (r v L : ℕ)
    (hv : 7 ≤ v) (reserve : 2 * (L + 7) ≤ 2^(3*r)*v) :
    ∀ i ≤ 3*r, L ≤ collatzStep^[i] (2^(3*r)*v-7) := by
  induction r generalizing v with
  | zero =>
    intro i hi
    have iz : i = 0 := by omega
    subst i
    simp at reserve ⊢
    omega
  | succ r ih =>
    let a := 2^(3*r)*v
    have ha : 7 ≤ a := by
      have p : 0 < (2:ℕ)^(3*r) := by positivity
      dsimp [a]
      exact hv.trans (Nat.le_mul_of_pos_left _ p)
    have fac : 2^(3*(r+1))*v = 8*a := by
      rw [show 3*(r+1)=3*r+3 by omega, pow_add]
      dsimp [a]
      ring
    rw [fac] at reserve ⊢
    have s1 : collatzStep (8*a-7) = 12*a-10 := by
      unfold collatzStep
      split_ifs <;> omega
    have s2 : collatzStep (12*a-10) = 6*a-5 := by
      unfold collatzStep
      split_ifs <;> omega
    have s3 : collatzStep (6*a-5) = 9*a-7 := by
      unfold collatzStep
      split_ifs <;> omega
    intro i hi
    rcases i with _ | i
    · simp; omega
    rcases i with _ | i
    · simp [Function.iterate_succ_apply, s1]; omega
    rcases i with _ | i
    · simp [Function.iterate_succ_apply, s1, s2]; omega
    have next : 2^(3*r)*(9*v) = 9*a := by dsimp [a]; ring
    have bound : 2*(L+7) ≤ 2^(3*r)*(9*v) := by rw [next]; omega
    have hnext := ih (9*v) (by omega) bound i (by omega)
    rw [next] at hnext
    simpa only [Function.iterate_succ_apply, s1, s2, s3] using hnext

theorem source_survives (h x : ℕ)
    (eq : 81*x+289 = 1792*64^h) :
    ∀ i ≤ 6*h+5, x ≤ collatzStep^[i] x := by
  let u := (64:ℕ)^h
  change 81*x+289 = 1792*u at eq
  have up : 0 < u := by dsimp [u]; positivity
  let x1 := collatzStep x
  let x2 := collatzStep x1
  let x3 := collatzStep x2
  let x4 := collatzStep x3
  let x5 := collatzStep x4
  have e1 : 81*x1+393 = 2688*u := by
    dsimp [x1]; unfold collatzStep; split_ifs <;> omega
  have e2 : 81*x2+549 = 4032*u := by
    change 81*collatzStep x1+549 = 4032*u
    unfold collatzStep; split_ifs <;> omega
  have e3 : 81*x3+783 = 6048*u := by
    change 81*collatzStep x2+783 = 6048*u
    unfold collatzStep; split_ifs <;> omega
  have e4 : 81*x4+1134 = 9072*u := by
    change 81*collatzStep x3+1134 = 9072*u
    unfold collatzStep; split_ifs <;> omega
  have e5 : x5 = 56*u-7 := by
    change collatzStep x4 = 56*u-7
    unfold collatzStep; split_ifs <;> omega
  have factor : 2^(3*(2*h+1))*7 = 56*u := by
    rw [show 3*(2*h+1)=6*h+3 by omega, pow_add, pow_mul]
    dsimp [u]
    norm_num
    ring
  have reserve : 2*(x+7) ≤ 2^(3*(2*h+1))*7 := by rw [factor]; omega
  intro i hi
  by_cases short : i < 5
  · interval_cases i <;> simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    all_goals first | omega | change x ≤ x1; omega | change x ≤ x2; omega | change x ≤ x3; omega | change x ≤ x4; omega
  · have rem : i-5 ≤ 3*(2*h+1) := by omega
    have tail := cycle_lower (2*h+1) 7 x (by decide) reserve (i-5) rem
    rw [factor, ← e5] at tail
    rw [show i = (i-5)+5 by omega, Function.iterate_add_apply]
    exact tail

theorem source_size (h x : ℕ) (eq : 81*x+289 = 1792*64^h) :
    Nat.size x ≤ 6*h+5 := by
  apply Nat.size_le.mpr
  have lt : x < 32*64^h := by omega
  rw [pow_add, pow_mul]
  norm_num
  omega

theorem source_survives_size (h x : ℕ) (eq : 81*x+289 = 1792*64^h) :
    ∀ i ≤ Nat.size x, x ≤ collatzStep^[i] x := by
  intro i hi
  exact source_survives h x eq i (hi.trans (source_size h x eq))

/-- Exact physical relation between the row-7869 source and parent. -/
theorem row7869_relation (t : ℕ) :
    127741546+80621568*t = 162*(788527+497664*t)+172 := by omega

theorem row4431_relation (t : ℕ) :
    137031274+80621568*t = 162*(845871+497664*t)+172 := by omega

end Collatz.PrincipiaSparseShadow

#print axioms Collatz.PrincipiaSparseShadow.source_survives_size
#print axioms Collatz.PrincipiaSparseShadow.row7869_relation
#print axioms Collatz.PrincipiaSparseShadow.row4431_relation
