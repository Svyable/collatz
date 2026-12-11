import ProfileDyadicSeam

/-!
# First descents on the surviving 2^49 source ray

The source progression is the intersection of request row 18551 with the
2^49 seam in the pinned Principia table. These theorems certify the orbit
arithmetic on the entire progression. They do not certify row membership or
claim that the last residue class survives the full source fuel.
-/

open Function
open Collatz.ProfileDyadicSeam (affine_iterate affine_source_drop gain)

namespace Collatz.Seam49Front

private theorem grows_within_prefix (clock x d t i : ℕ) (h : i ≤ clock)
    (hbase : x ≤ collatzStep^[i] x) (hslope : 2^i ≤ gain i x) :
    x + 2^clock * (d*t) ≤ collatzStep^[i] (x + 2^clock * (d*t)) := by
  have he : 2^clock * (d*t) = 2^i * (2^(clock-i) * (d*t)) := by
    calc
      _ = (2^i * 2^(clock-i)) * (d*t) := by
        rw [← Nat.pow_add, show i + (clock-i) = clock by omega]
      _ = _ := Nat.mul_assoc _ _ _
  rw [he, affine_iterate]
  exact Nat.add_le_add hbase (Nat.mul_le_mul_right _ hslope)

def source49 (j : ℕ) : ℕ := 3608388104640629513343 + 20171514644601394692096*j
def firstDropAt (x k : ℕ) : Prop :=
  (0 < collatzStep^[k] x ∧ collatzStep^[k] x < x) ∧ ∀ i < k, x ≤ collatzStep^[i] x

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem odd_first (j : ℕ) : firstDropAt (source49 (1+2*j)) 64 := by
  have ha : source49 (1+2*j) = 23779902749242024205439 + 2^64 * (2187*j) := by
    unfold source49
    ring
  rw [ha]
  refine ⟨affine_source_drop (d := 2187) (by decide) (by decide) (by decide) _, ?_⟩
  intro i hi
  have ok : ∀ f : Fin 64, 23779902749242024205439 ≤
      collatzStep^[f.val] 23779902749242024205439 ∧ 2^f.val ≤ gain f.val 23779902749242024205439 := by decide
  exact grows_within_prefix _ _ _ _ _ (by omega) (ok ⟨i,hi⟩).1 (ok ⟨i,hi⟩).2

theorem zero_mod_four_first (j : ℕ) : firstDropAt (source49 (4*j)) 65 := by
  have ha : source49 (4*j) = 3608388104640629513343 + 2^65 * (2187*j) := by
    unfold source49
    ring
  rw [ha]
  refine ⟨affine_source_drop (d := 2187) (by decide) (by decide) (by decide) _, ?_⟩
  intro i hi
  have ok : ∀ f : Fin 65, 3608388104640629513343 ≤
      collatzStep^[f.val] 3608388104640629513343 ∧ 2^f.val ≤ gain f.val 3608388104640629513343 := by decide
  exact grows_within_prefix _ _ _ _ _ (by omega) (ok ⟨i,hi⟩).1 (ok ⟨i,hi⟩).2

theorem two_mod_four_no_drop (j i : ℕ) (hi : i ≤ 65) :
    source49 (2+4*j) ≤ collatzStep^[i] (source49 (2+4*j)) := by
  have ha : source49 (2+4*j) = 43951417393843418897535 + 2^65 * (2187*j) := by
    unfold source49
    ring
  rw [ha]
  have ok : ∀ f : Fin 66, 43951417393843418897535 ≤
      collatzStep^[f.val] 43951417393843418897535 ∧ 2^f.val ≤ gain f.val 43951417393843418897535 := by decide
  exact grows_within_prefix _ _ _ _ _ hi (ok ⟨i,by omega⟩).1 (ok ⟨i,by omega⟩).2

end Collatz.Seam49Front

#print axioms Collatz.Seam49Front.odd_first
#print axioms Collatz.Seam49Front.zero_mod_four_first
#print axioms Collatz.Seam49Front.two_mod_four_no_drop
