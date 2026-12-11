import Seam49Front

/-! A periodic odd suffix supplies arbitrarily large full-bit-length no-drop witnesses
on the surviving row. The source coordinates refer to the pinned request table. -/

open Function
open Collatz.ProfileDyadicSeam (affine_iterate gain)
open Collatz.Seam49Front (source49)

namespace Collatz.Seam49Unbounded

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private abbrev x : ℕ := 444301389950094960117619839
private abbrev y : ℕ := 1055360282984253028750660537
private abbrev c : ℕ := 1570042899082081611640534563
private abbrev a : ℕ := 512139414202687530765592
private abbrev period : ℕ := 1046695266054721074427023042

def index (j : ℕ) : ℕ := 22026 + 32768*j

private theorem source_eq (j : ℕ) :
    source49 (index j) = x + 2^78 * (2187*j) := by
  unfold source49 index x
  ring

private theorem prefix_nondrop (j i : ℕ) (hi : i ≤ 78) :
    source49 (index j) ≤ collatzStep^[i] (source49 (index j)) := by
  have h : ∀ f : Fin 79, x ≤ collatzStep^[f.val] x ∧ 2^f.val ≤ gain f.val x := by decide
  obtain ⟨hb, hg⟩ := h ⟨i, by omega⟩
  have e : 2^78 * (2187*j) = 2^i * (2^(78-i) * (2187*j)) := by
    calc
      _ = (2^i * 2^(78-i)) * (2187*j) := by
        rw [← pow_add, show i + (78-i) = 78 by omega]
      _ = _ := Nat.mul_assoc _ _ _
  rw [source_eq, e, affine_iterate]
  exact Nat.add_le_add hb (Nat.mul_le_mul_right _ hg)

private theorem endpoint (j : ℕ) :
    collatzStep^[78] (source49 (index j)) = y + c*j := by
  rw [source_eq, affine_iterate, show collatzStep^[78] x = y by decide,
    show gain 78 x = 3^50 by decide]
  unfold c
  ring

private theorem odd_step (k u : ℕ) (hu : 0 < u) :
    collatzStep (2^(k+1)*u-1) = 2^k*(3*u)-1 := by
  rw [pow_succ]
  have hpos : 0 < 2^k*u := Nat.mul_pos (by positivity) hu
  have he : 2^k * 2 * u = 2*(2^k*u) := by ring
  rw [he]
  unfold collatzStep
  have ho : (2*(2^k*u)-1)%2 ≠ 0 := by omega
  rw [ite_eq_right ho, show 2^k*(3*u) = 3*(2^k*u) by ring]
  omega

private theorem odd_prefix (l u i : ℕ) (hu : 0 < u) (hi : i ≤ l) :
    2^l*u-1 ≤ collatzStep^[i] (2^l*u-1) := by
  induction i generalizing l u with
  | zero => simp
  | succ i ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    rw [Function.iterate_succ_apply, odd_step k u hu]
    exact (Nat.sub_le_sub_right (by rw [pow_succ, mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)) 1).trans
      (ih k (3*u) (by omega) (by omega))

private theorem clock_mod (h : ℕ) :
    a * 2^(13 + period*h) ≡ y+1 [MOD c] := by
  have hc : c = 3^57 := by decide
  have hcop : Nat.Coprime 2 c := by decide
  have ht : Nat.totient c = period := by
    rw [hc, show (57:ℕ) = 56+1 by decide, Nat.totient_prime_pow_succ (by decide : Nat.Prime 3) 56]
    decide
  have hpow := Nat.ModEq.pow_totient hcop
  rw [ht] at hpow
  have hn : 2^(period*h) ≡ 1 [MOD c] := by
    simpa only [pow_mul, one_pow] using hpow.pow h
  rw [pow_add, ← mul_assoc]
  exact (by simpa only [mul_one] using hn.mul_left (a * 2^13) :
    a * 2^13 * 2^(period*h) ≡ a * 2^13 [MOD c]).trans (by decide)

private theorem witness (h : ℕ) :
    ∃ j : ℕ, y + c*j + 1 = a * 2^(13 + period*h) := by
  have hp : 13 ≤ 13 + period*h := Nat.le_add_right _ _
  have hm : 2^13 ≤ 2^(13 + period*h) := Nat.pow_le_pow_right (by decide) hp
  have hy : y+1 ≤ a * 2^(13+period*h) :=
    (by decide : y+1 ≤ a * 2^13).trans (Nat.mul_le_mul_left _ hm)
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hy).mp (clock_mod h).symm
  exact ⟨j, by omega⟩

private theorem fuel_bound (l j : ℕ) (hl : 13 ≤ l) (hj : y+c*j+1 = a*2^l) :
    Nat.size (source49 (index j)) ≤ 78+l := by
  apply Nat.size_le.mpr
  rw [source_eq, pow_add]
  have hd : 4*2187*j < 3*2^l := by
    have hlt : 4*a < 3*3^50 := by decide
    have h : (3^50)*(4*2187*j) < (3^50)*(3*2^l) := by
      calc
        _ = 4*(c*j) := by unfold c; ring
        _ ≤ (4*a)*2^l := by rw [mul_assoc, ← hj]; omega
        _ < _ := by simpa only [mul_left_comm (3:ℕ) (3^50), mul_assoc] using Nat.mul_lt_mul_of_pos_right hlt (by positivity : 0 < 2^l)
    exact Nat.lt_of_mul_lt_mul_left h
  have hh : x < 2^76 * 2^l := by
    have hm := Nat.pow_le_pow_right (n := 2) (by decide) hl
    exact (by decide : x < 2^76 * 2^13).trans_le (Nat.mul_le_mul_left _ hm)
  have he : (2^78:ℕ) = 4*2^76 := by decide
  rw [he]
  calc
    _ < 2^76*2^l + 2^76*(3*2^l) := by
      have h := Nat.mul_lt_mul_of_pos_left hd (by decide : 0 < 2^76)
      calc
        _ = x + 2^76*(4*2187*j) := by ring
        _ < _ := Nat.add_lt_add hh h
    _ = _ := by ring

private theorem full_fuel (l j : ℕ) (hl : 13 ≤ l) (hj : y+c*j+1 = a*2^l) :
    ∀ i ≤ Nat.size (source49 (index j)),
      source49 (index j) ≤ collatzStep^[i] (source49 (index j)) := by
  intro i hi
  by_cases hs : i ≤ 78
  · exact prefix_nondrop j i hs
  let d := i-78
  have he : i = d+78 := by dsimp [d]; omega
  have hd : d ≤ l := by have := fuel_bound l j hl hj; dsimp [d]; omega
  have hy : y+c*j = 2^l*a-1 := by rw [mul_comm (2^l) a]; omega
  rw [he, Function.iterate_add_apply, endpoint, hy]
  have hp := prefix_nondrop j 78 le_rfl
  rw [endpoint, hy] at hp
  exact hp.trans (odd_prefix l a d (by decide) hd)

/-- The fixed row's affine coordinates give full-fuel survivors with unbounded indices.
This is no assertion about termination beyond the source's bit-length fuel. -/
theorem unbounded_full_fuel (M : ℕ) :
    ∃ j ≥ M, ∀ i ≤ Nat.size (source49 (index j)),
      source49 (index j) ≤ collatzStep^[i] (source49 (index j)) := by
  let h := y+1+c*M
  obtain ⟨j,hj⟩ := witness h
  have hlarge : h < a * 2^(13+period*h) := by
    have hle : h ≤ 13+period*h := by
      have hh : h ≤ period*h := by
        simpa only [one_mul] using (Nat.mul_le_mul_right h (by decide : 1 ≤ period))
      exact hh.trans (Nat.le_add_left _ _)
    have htwo := Nat.lt_two_pow_self (n := 13+period*h)
    exact (hle.trans_lt htwo).trans_le (by
      simpa only [one_mul] using Nat.mul_le_mul_right (2^(13+period*h)) (by decide : 1 ≤ a))
  refine ⟨j, ?_, full_fuel _ _ (Nat.le_add_right _ _) hj⟩
  by_contra he
  have hm := Nat.mul_le_mul_left c (by omega : j ≤ M)
  have heq : h = y+1+c*M := rfl
  omega

/-- Exact intersection coordinates for decoded request row 18551. -/
theorem row_coordinates (j : ℕ) :
    ∃ q t : ℕ, j ≤ q ∧ Odd q ∧
      10 + 144*2^49*q = 44386714 + 25509168*t ∧
      source49 (index j) = 62348415 + 35831808*t := by
  refine ⟨31689+177147*index j, 12399636377547428253+18446744073709551616*j, ?_, ?_, ?_, ?_⟩
  · unfold index
    omega
  · unfold index
    exact ⟨1950935755 + (177147*16384)*j, by ring⟩
  · unfold index
    ring
  · unfold index source49
    ring

end Collatz.Seam49Unbounded

#print axioms Collatz.Seam49Unbounded.unbounded_full_fuel
#print axioms Collatz.Seam49Unbounded.row_coordinates
