import Collatz.Scaleup.P1

/-! Delayed contraction families after the even-valuation one-halving exit.
The growth and contraction blocks are proved uniformly in their repetition
counts, not by enumerating residue classes. -/

namespace Collatz.OneHalvingDelayed

open Collatz.Scaleup.P1

/-- Three shortcut steps of pattern OOE. -/
theorem grow_block (y : ℕ) (hy : y % 8 = 3) :
    8 * (iter collatzT 3 y + 5) = 9 * (y + 5) ∧
      2 * iter collatzT 3 y ≤ 3 * y := by
  obtain ⟨t, ht⟩ : ∃ t, y = 8*t+3 := ⟨y/8, by omega⟩
  subst y
  have h1 : collatzT (8*t+3) = 12*t+5 := by
    rw [collatzT_of_odd (by omega)]
    omega
  have h2 : collatzT (12*t+5) = 18*t+8 := by
    rw [collatzT_of_odd (by omega)]
    omega
  have h3 : collatzT (18*t+8) = 9*t+4 := by
    rw [collatzT_of_even (by omega)]
    omega
  change 8*(collatzT (collatzT (collatzT (8*t+3)))+5) =
    9*(8*t+3+5) ∧ 2*collatzT (collatzT (collatzT (8*t+3))) ≤ 3*(8*t+3)
  rw [h1,h2,h3]
  omega

/-- Four shortcut steps of pattern OOEE. -/
theorem shrink_block (y : ℕ) (hy : y % 16 = 3) :
    16 * iter collatzT 4 y = 9 * y + 5 ∧
      3 * iter collatzT 4 y ≤ 2 * y := by
  obtain ⟨t, ht⟩ : ∃ t, y = 16*t+3 := ⟨y/16, by omega⟩
  subst y
  have h1 : collatzT (16*t+3) = 24*t+5 := by
    rw [collatzT_of_odd (by omega)]
    omega
  have h2 : collatzT (24*t+5) = 36*t+8 := by
    rw [collatzT_of_odd (by omega)]
    omega
  have h3 : collatzT (36*t+8) = 18*t+4 := by
    rw [collatzT_of_even (by omega)]
    omega
  have h4 : collatzT (18*t+4) = 9*t+2 := by
    rw [collatzT_of_even (by omega)]
    omega
  change 16*collatzT (collatzT (collatzT (collatzT (16*t+3)))) =
    9*(16*t+3)+5 ∧ 3*collatzT (collatzT (collatzT (collatzT (16*t+3)))) ≤ 2*(16*t+3)
  rw [h1,h2,h3,h4]
  omega

theorem grow_run (k y d : ℕ) (h : y+5 = 8^k*d) :
    iter collatzT (3*k) y + 5 = 9^k*d ∧
      2^k * iter collatzT (3*k) y ≤ 3^k*y := by
  induction k generalizing y d with
  | zero => simp [iter] at h ⊢; exact h
  | succ k ih =>
    have he : y+5 = 8*(8^k*d) := by rw [h, pow_succ]; ring
    have hb := grow_block y (by omega)
    let v := iter collatzT 3 y
    have hv : v+5 = 8^k*(9*d) := by
      have eq : 8*(v+5) = 8*(8^k*(9*d)) := by
        change 8*(iter collatzT 3 y+5) = _
        rw [hb.1, he]
        ring
      omega
    have hi := ih v (9*d) hv
    rw [show 3*(k+1)=3*k+3 by omega, iter_add]
    change iter collatzT (3*k) v+5 = 9^(k+1)*d ∧
      2^(k+1)*iter collatzT (3*k) v ≤ 3^(k+1)*y
    constructor
    · rw [hi.1,pow_succ]; ring
    · rw [pow_succ,pow_succ]
      calc
        _ = 2*(2^k*iter collatzT (3*k) v) := by ring
        _ ≤ 2*(3^k*v) := Nat.mul_le_mul_left 2 hi.2
        _ = 3^k*(2*v) := by ring
        _ ≤ 3^k*(3*y) := Nat.mul_le_mul_left _ hb.2
        _ = _ := by ring

theorem shrink_run (l y d : ℕ) (h : 7*y = 5+16^l*d) :
    7 * iter collatzT (4*l) y = 5+9^l*d ∧
      3^l * iter collatzT (4*l) y ≤ 2^l*y := by
  induction l generalizing y d with
  | zero => simp [iter] at h ⊢; exact h
  | succ l ih =>
    have he : 7*y = 5+16*(16^l*d) := by rw [h,pow_succ]; ring
    have hm : y % 16 = 3 := by omega
    have hb := shrink_block y hm
    let v := iter collatzT 4 y
    have hv : 7*v = 5+16^l*(9*d) := by
      have eq : 16*v = 9*y+5 := hb.1
      have he' : 7*y = 5+16*(16^l*d) := he
      have eq' : 16^l*(9*d) = 9*(16^l*d) := by ring
      rw [eq']
      omega
    have hi := ih v (9*d) hv
    rw [show 4*(l+1)=4*l+4 by omega, iter_add]
    change 7*iter collatzT (4*l) v = 5+9^(l+1)*d ∧
      3^(l+1)*iter collatzT (4*l) v ≤ 2^(l+1)*y
    constructor
    · rw [hi.1,pow_succ]; ring
    · rw [pow_succ,pow_succ]
      calc
        _ = 3*(3^l*iter collatzT (4*l) v) := by ring
        _ ≤ 3*(2^l*v) := Nat.mul_le_mul_left 3 hi.2
        _ = 2^l*(3*v) := by ring
        _ ≤ 2^l*(2*y) := Nat.mul_le_mul_left _ hb.2
        _ = _ := by ring

private theorem cancel_pos {a b c : ℕ} (hc : 0 < c) (h : c*a ≤ c*b) : a ≤ b := by
  by_contra! hbad
  have hlt : c*b < c*a := Nat.mul_lt_mul_of_pos_left hbad hc
  omega

/-- Every prescribed growth block can be paid by one extra shrinking block. -/
theorem compensated_run (r k y d e : ℕ)
    (hg : y+5 = 8^k*d)
    (hs : 7*iter collatzT (3*k) y = 5+16^(r+k)*e) :
    let x := iter collatzT (4*(r+k)) (iter collatzT (3*k) y)
    0 < x ∧ 3^r*x ≤ 2^r*y := by
  let z := iter collatzT (3*k) y
  let x := iter collatzT (4*(r+k)) z
  have hG := (grow_run k y d hg).2
  have hS := shrink_run (r+k) z e hs
  have hpos : 0 < x := by
    have hh : 7*x = 5+9^(r+k)*e := hS.1
    omega
  have hbound : 3^(r+k)*x ≤ 2^(r+k)*z := hS.2
  have hmul : (2^k*3^k)*(3^r*x) ≤ (2^k*3^k)*(2^r*y) := calc
    _ = 2^k*(3^(r+k)*x) := by rw [pow_add]; ring
    _ ≤ 2^k*(2^(r+k)*z) := Nat.mul_le_mul_left _ hbound
    _ = 2^(r+k)*(2^k*z) := by ring
    _ ≤ 2^(r+k)*(3^k*y) := Nat.mul_le_mul_left _ hG
    _ = _ := by rw [pow_add]; ring
  exact ⟨hpos, cancel_pos (by positivity) hmul⟩

/-- A compensated exit family descends below the original origin, not merely
below the exit. The exit reachability and size bound are explicit premises. -/
theorem bridge_from_exit (r k u y d e t : ℕ) (hr : 2 ≤ r) (hu : 0 < u)
    (hy : iter collatzT t (2^r*u-1) = y)
    (hsize : 2*y ≤ 3^r*u)
    (hg : y+5 = 8^k*d)
    (hs : 7*iter collatzT (3*k) y = 5+16^(r+k)*e) :
    ∃ j : ℕ, 0 < iter collatzT j (2^r*u-1) ∧
      iter collatzT j (2^r*u-1) < 2^r*u-1 := by
  let x := iter collatzT (4*(r+k)) (iter collatzT (3*k) y)
  have hh : 0 < x ∧ 3^r*x ≤ 2^r*y := compensated_run r k y d e hg hs
  have hmul : 3^r*(2*x) ≤ 3^r*(2^r*u) := calc
    _ = 2*(3^r*x) := by ring
    _ ≤ 2*(2^r*y) := Nat.mul_le_mul_left 2 hh.2
    _ = 2^r*(2*y) := by ring
    _ ≤ 2^r*(3^r*u) := Nat.mul_le_mul_left _ hsize
    _ = _ := by ring
  have hsmall : 2*x ≤ 2^r*u := cancel_pos (by positivity) hmul
  have hr' : r = 2+(r-2) := by omega
  have hp : 4 ≤ 2^r := by
    rw [hr',pow_add]
    have hp0 : 0 < (2:ℕ)^(r-2) := by positivity
    norm_num only [show (2:ℕ)^2 = 4 by decide]
    omega
  have hbig : 4 ≤ 2^r*u := calc
    4 ≤ 2^r := hp
    _ = 2^r*1 := by simp
    _ ≤ 2^r*u := Nat.mul_le_mul_left _ (by omega)
  refine ⟨4*(r+k)+(3*k+t), ?_⟩
  rw [iter_add,iter_add,hy]
  change 0 < x ∧ x < 2^r*u-1
  exact ⟨hh.1, by omega⟩

#print axioms grow_block
#print axioms shrink_block
#print axioms grow_run
#print axioms shrink_run
#print axioms compensated_run
#print axioms bridge_from_exit

end Collatz.OneHalvingDelayed
