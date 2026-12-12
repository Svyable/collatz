import ProfileDyadicSeam

/-! A fixed forward wallet excludes every long odd-tail extension on the chosen
valuation-49 subray of packed Principia request row 18551. -/

open Function
open Collatz.ProfileDyadicSeam (affine_iterate gain)

namespace Collatz.Seam49Tail

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def parent (j : ℕ) : ℕ :=
  10 + 144*2^49*(31689 + 177147*(22026 + 32768*j))

def afterPrefix (j : ℕ) : ℕ :=
  1055360282984253028750660537 + 3^57*j

/-- Exact clock-78 endpoint on the source subray, not on the physical parent. -/
theorem afterPrefix_is_iterate (j : ℕ) :
    collatzStep^[78] (444301389950094960117619839 + 2^78*(2187*j)) =
      afterPrefix j := by
  rw [affine_iterate,
    show collatzStep^[78] 444301389950094960117619839 = 1055360282984253028750660537 by decide,
    show gain 78 444301389950094960117619839 = 3^50 by decide]
  unfold afterPrefix
  ring

private abbrev seed : ℕ := 7095524278290103799623842791434

private theorem residue {j : ℕ} (h : 2^40 ∣ afterPrefix j + 1) :
    j % 2^40 = 210746933250 := by
  have hz : afterPrefix j + 1 ≡ 0 [MOD 2^40] := by
    exact Nat.modEq_zero_iff_dvd.mpr h
  have hr : afterPrefix 210746933250 + 1 ≡ 0 [MOD 2^40] := by decide
  have hs : (1055360282984253028750660537+1) + 3^57*j ≡
      (1055360282984253028750660537+1) + 3^57*210746933250 [MOD 2^40] := by
    simpa only [afterPrefix, Nat.add_right_comm] using hz.trans hr.symm
  have hm := (Nat.ModEq.add_left_cancel' _ hs).mul_left 934334327179
  have hinv : 934334327179 * 3^57 ≡ 1 [MOD 2^40] := by decide
  rw [← Nat.mul_assoc, ← Nat.mul_assoc] at hm
  have he := ((hinv.mul_right j).symm.trans hm).trans (hinv.mul_right 210746933250)
  simpa only [one_mul, Nat.ModEq, show (210746933250:ℕ) % 2^40 = 210746933250 by decide] using he

private theorem paid_seed (t : ℕ) :
    let B := seed + 2^108*t
    (0 < collatzStep^[91] B ∧ 196609 * collatzStep^[91] B ≤ B) ∧
      (0 < collatzStep^[108] (9*B-1) ∧ 196609 * collatzStep^[108] (9*B-1) ≤ B) := by
  dsimp only
  have hL : seed + 2^108*t = seed + 2^91*(2^17*t) := by ring
  have hR : 9*(seed + 2^108*t)-1 = 63859718504610934196614585122905 + 2^108*(9*t) := by
    unfold seed
    norm_num
    omega
  have eL : collatzStep^[91] (seed + 2^108*t) = 25399934814807246780628993 + 1161683025219092623645605888*t := by
    rw [hL, affine_iterate, show collatzStep^[91] seed = 25399934814807246780628993 by decide,
      show gain 91 seed = 8862938119652501095929 by decide]
    ring
  have eR : collatzStep^[108] (9*(seed + 2^108*t)-1) =
      34328630467519068492493318 + 1570042899082081611640534563*t := by
    rw [hR, affine_iterate, show collatzStep^[108] 63859718504610934196614585122905 = 34328630467519068492493318 by decide,
      show gain 108 63859718504610934196614585122905 = 174449211009120179071170507 by decide]
    ring
  rw [eL, eR]
  unfold seed
  omega

/-- Any extension of this subray with forty odd steps after clock 78 pays both
forward endpoints within the parent bit-length budget. -/
theorem long_tail_pays (j : ℕ) (h : 2^40 ∣ afterPrefix j + 1) :
    let B := parent j
    108 ≤ Nat.size B ∧
      (0 < collatzStep^[91] B ∧ 196609 * collatzStep^[91] B ≤ B) ∧
      (0 < collatzStep^[108] (9*B-1) ∧ 196609 * collatzStep^[108] (9*B-1) ≤ B) := by
  have hj : j = 210746933250 + 2^40*(j/2^40) := by
    calc
      j = j % 2^40 + 2^40*(j/2^40) := (Nat.mod_add_div j (2^40)).symm
      _ = _ := congrArg (fun x : ℕ => x + 2^40*(j/2^40)) (residue h)
  let t := 305589 + 1594323*(j/2^40)
  have hb : parent j = seed + 2^108*t := by
    unfold parent seed t
    conv_lhs => rw [hj]
    ring
  dsimp only
  rw [hb]
  refine ⟨?_, paid_seed t⟩
  apply Nat.le_of_lt
  apply Nat.lt_size.mpr
  unfold t
  omega

end Collatz.Seam49Tail

#print axioms Collatz.Seam49Tail.long_tail_pays

#print axioms Collatz.Seam49Tail.afterPrefix_is_iterate
