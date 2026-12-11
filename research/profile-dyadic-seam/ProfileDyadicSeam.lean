import Collatz.Engine

/-!
# Profile214 dyadic seam certificates

The finite request-ray census is separate from the Lean facts below. In
particular, the wallet implication does not assert sparse membership.
-/

namespace Collatz.ProfileDyadicSeam

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def gain : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j + 1, x => (if x % 2 = 0 then 1 else 3) * gain j (collatzStep x)

private theorem step_add_even (x d : ℕ) :
    collatzStep (x + 2 * d) =
      collatzStep x + (if x % 2 = 0 then 1 else 3) * d := by
  have h : (x + 2 * d) % 2 = x % 2 := by omega
  by_cases hx : x % 2 = 0 <;>
    simp only [collatzStep, h, hx, ite_true, ite_false] <;> omega

/-- A dyadic cylinder follows one word, with the common numerator gain. -/
theorem affine_iterate (j x d : ℕ) :
    collatzStep^[j] (x + 2 ^ j * d) = collatzStep^[j] x + gain j x * d := by
  induction j generalizing x d with
  | zero => simp [gain]
  | succ j ih =>
    simp only [Function.iterate_succ_apply]
    rw [show x + 2 ^ (j + 1) * d = x + 2 * (2 ^ j * d) by rw [pow_succ]; ring,
      step_add_even]
    let g : ℕ := if x % 2 = 0 then 1 else 3
    change collatzStep^[j] (collatzStep x + g * (2 ^ j * d)) =
      collatzStep^[j] (collatzStep x) + gain (j + 1) x * d
    rw [show g * (2 ^ j * d) = 2 ^ j * (g * d) by ring, ih]
    change collatzStep^[j] (collatzStep x) + gain j (collatzStep x) * (g * d) =
      collatzStep^[j] (collatzStep x) + (g * gain j (collatzStep x)) * d
    ring

def parent (q : ℕ) : ℕ := 10 + 9 * 2 ^ 20 * q

theorem seam_twenty (q : ℕ) :
    collatzStep^[20] (parent q) = 2 + 3 ^ 11 * q ∧
    collatzStep^[20] (9 * parent q - 1) = 2 + 3 ^ 13 * q := by
  constructor
  · rw [show parent q = 10 + 2 ^ 20 * (9 * q) by unfold parent; ring,
      affine_iterate, show collatzStep^[20] 10 = 2 by decide,
      show gain 20 10 = 3 ^ 9 by decide]
    ring
  · rw [show 9 * parent q - 1 = 89 + 2 ^ 20 * (81 * q)
        by unfold parent; norm_num; omega,
      affine_iterate, show collatzStep^[20] 89 = 2 by decide,
      show gain 20 89 = 3 ^ 9 by decide]
    ring

/-- A single contracting prefix rejects every member of a compatible request ray. -/
theorem affine_source_drop {j y d : ℕ}
    (hp : 0 < collatzStep^[j] y) (hd : collatzStep^[j] y < y)
    (hs : gain j y * d ≤ 2 ^ j * d) (t : ℕ) :
    0 < collatzStep^[j] (y + 2 ^ j * (d * t)) ∧
      collatzStep^[j] (y + 2 ^ j * (d * t)) < y + 2 ^ j * (d * t) := by
  rw [affine_iterate]
  constructor
  · omega
  · have h := Nat.mul_le_mul_right t hs
    simp only [Nat.mul_assoc] at h
    omega

def deepParent (q : ℕ) : ℕ := 10 + 9 * 2 ^ 89 * q

theorem deep_eighty_nine (q : ℕ) :
    collatzStep^[89] (deepParent q) = 1 + 3 ^ 45 * q ∧
    collatzStep^[89] (9 * deepParent q - 1) = 1 + 3 ^ 47 * q := by
  constructor
  · rw [show deepParent q = 10 + 2 ^ 89 * (9 * q) by unfold deepParent; ring,
      affine_iterate, show collatzStep^[89] 10 = 1 by decide,
      show gain 89 10 = 3 ^ 43 by decide]
    ring
  · rw [show 9 * deepParent q - 1 = 89 + 2 ^ 89 * (81 * q)
        by unfold deepParent; norm_num; omega,
      affine_iterate, show collatzStep^[89] 89 = 1 by decide,
      show gain 89 89 = 3 ^ 43 by decide]
    ring

/-- Numerical wallet inequalities on the deep family; no assertion that it is sparse. -/
theorem deep_wallet {q : ℕ} (hq : 0 < q) :
    196609 * (collatzStep^[89] (deepParent q)) ≤ deepParent q ∧
    196609 * (collatzStep^[89] (9 * deepParent q - 1)) ≤ deepParent q := by
  obtain ⟨hl, hr⟩ := deep_eighty_nine q
  rw [hl, hr]
  unfold deepParent
  norm_num; omega

end Collatz.ProfileDyadicSeam

#print axioms Collatz.ProfileDyadicSeam.affine_iterate
#print axioms Collatz.ProfileDyadicSeam.seam_twenty
#print axioms Collatz.ProfileDyadicSeam.affine_source_drop
#print axioms Collatz.ProfileDyadicSeam.deep_eighty_nine
#print axioms Collatz.ProfileDyadicSeam.deep_wallet
