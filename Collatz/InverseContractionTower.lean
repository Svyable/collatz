import Collatz.Engine

/-!
# Variable-length inverse contraction tower

Extends the single 8/9 contraction in PR #12 (postprint dd15214).
For s >= 1 and k >= 1, put w+1 = 3*k*8^s and z+1 = 3*k*9^s.
Two exact orbit words carry the gate at w to the s-th companion of z:
  T^(2s)(w) = 2^s*(z+1)-1,
  T^(3s)(6w+1) = 6z+1.
Thus paying the smaller gate buys an equivalence of comparisons, not
the original gate by itself. No uniform termination or Residual11
coverage is asserted. Candidate formalization awaiting exact-head CI.
-/

namespace Collatz.InverseContractionTower

private theorem twoClimb (u : ℕ) (hu : 0 < u) :
    collatzStep^[2] (8*u-1) = 18*u-1 := by
  have h1 : collatzStep (8*u-1) = 12*u-1 := by
    unfold collatzStep
    split_ifs <;> omega
  have h2 : collatzStep (12*u-1) = 18*u-1 := by
    unfold collatzStep
    split_ifs <;> omega
  change collatzStep (collatzStep (8*u-1)) = 18*u-1
  rw [h1, h2]

private theorem gBlock (u : ℕ) (hu : 0 < u) :
    collatzStep^[3] (6*(8*u-1)+1) = 6*(9*u-1)+1 := by
  have h1 : collatzStep (6*(8*u-1)+1) = 72*u-7 := by
    unfold collatzStep
    split_ifs <;> omega
  have h2 : collatzStep (72*u-7) = 108*u-10 := by
    unfold collatzStep
    split_ifs <;> omega
  have h3 : collatzStep (108*u-10) = 6*(9*u-1)+1 := by
    unfold collatzStep
    split_ifs <;> omega
  change collatzStep (collatzStep (collatzStep (6*(8*u-1)+1))) =
    6*(9*u-1)+1
  rw [h1, h2, h3]

/-- Iterate the two-odd-step block without imposing a fixed clock bound. -/
theorem climbTower (s : ℕ) : ∀ u : ℕ, 0 < u →
    collatzStep^[2*s] (8^s*u-1) = 18^s*u-1 := by
  induction s with
  | zero => intro u hu; simp
  | succ s ih =>
    intro u hu
    rw [show 2*(s+1) = 2*s+2 by omega, Function.iterate_add_apply]
    rw [show (8:ℕ)^(s+1)*u = 8*(8^s*u) by rw [pow_succ]; ring]
    rw [twoClimb (8^s*u) (by positivity)]
    rw [show 18*((8:ℕ)^s*u) = 8^s*(18*u) by ring]
    rw [ih (18*u) (by omega)]
    rw [show (18:ℕ)^s*(18*u) = 18^(s+1)*u by rw [pow_succ]; ring]

/-- Iterate the odd-odd-even block on the other gate arm. -/
theorem gTower (s : ℕ) : ∀ u : ℕ, 0 < u →
    collatzStep^[3*s] (6*(8^s*u-1)+1) = 6*(9^s*u-1)+1 := by
  induction s with
  | zero => intro u hu; simp
  | succ s ih =>
    intro u hu
    rw [show 3*(s+1) = 3*s+3 by omega, Function.iterate_add_apply]
    rw [show (8:ℕ)^(s+1)*u = 8*(8^s*u) by rw [pow_succ]; ring]
    rw [gBlock (8^s*u) (by positivity)]
    rw [show 9*((8:ℕ)^s*u) = 8^s*(9*u) by ring]
    rw [ih (9*u) (by omega)]
    rw [show (9:ℕ)^s*(9*u) = 9^(s+1)*u by rw [pow_succ]; ring]

def lower (s k : ℕ) : ℕ := 8^s*(3*k)-1
def upper (s k : ℕ) : ℕ := 9^s*(3*k)-1
def companion (s k : ℕ) : ℕ := 18^s*(3*k)-1

theorem companion_eq (s k : ℕ) (hk : 0 < k) :
    companion s k = 2^s*(upper s k+1)-1 := by
  have hpos : 0 < (9:ℕ)^s*(3*k) := by positivity
  have hcancel : (9:ℕ)^s*(3*k)-1+1 = 9^s*(3*k) := by omega
  unfold companion upper
  rw [hcancel, show (18:ℕ) = 2*9 by decide, mul_pow]
  rw [Nat.mul_assoc]

private theorem powerGap (s : ℕ) : (8:ℕ)^(s+1) < 9^(s+1) := by
  induction s with
  | zero => decide
  | succ s ih =>
    have hpos : 0 < (8:ℕ)^(s+1) := by positivity
    rw [pow_succ, pow_succ]
    omega

theorem lower_admissible (s k : ℕ) (hs : 0 < s) (hk : 0 < k) :
    0 < lower s k ∧ lower s k < upper s k ∧ lower s k % 3 = 2 := by
  have hp : (8:ℕ)^s < 9^s := by
    cases s with
    | zero => omega
    | succ s => exact powerGap s
  have hmul : (8:ℕ)^s*(3*k) < 9^s*(3*k) :=
    Nat.mul_lt_mul_of_pos_right hp (by omega)
  have hp8 : 0 < (8:ℕ)^s*k := by positivity
  unfold lower upper
  rw [show (8:ℕ)^s*(3*k) = 3*(8^s*k) by ring] at hmul ⊢
  omega

theorem tower_identities (s k : ℕ) (hk : 0 < k) :
    collatzStep^[2*s] (lower s k) = companion s k ∧
    collatzStep^[3*s] (6*lower s k+1) = 6*upper s k+1 := by
  exact ⟨climbTower s (3*k) (by omega), gTower s (3*k) (by omega)⟩

def Gate (P : ℕ → Prop) (z : ℕ) : Prop := P z ↔ P (6*z+1)

private theorem iterLabel {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    {a b t : ℕ} (h : collatzStep^[t] a = b) : P a ↔ P b := by
  subst b
  induction t generalizing a with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact (hp a).trans (ih _)

/-- The paid gate transports to the larger right arm. No smaller-rank
payment is implicit in this lemma. -/
theorem paid_transport {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (s k : ℕ) (hk : 0 < k) (paid : Gate P (lower s k)) :
    P (companion s k) ↔ P (6*upper s k+1) := by
  obtain ⟨hl, hr⟩ := tower_identities s k hk
  exact (iterLabel hp hl).symm.trans (paid.trans (iterLabel hp hr))

/-- Genuine least-parent reduction, for all lengths s. It leaves a
companion comparison as an explicit obligation. -/
theorem least_parent_reduction {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (s k : ℕ) (hs : 0 < s) (hk : 0 < k)
    (below : ∀ m, 0 < m → m < upper s k → m % 3 = 2 → Gate P m) :
    Gate P (upper s k) ↔ (P (upper s k) ↔ P (companion s k)) := by
  obtain ⟨hpos, hlt, hmod⟩ := lower_admissible s k hs hk
  have h := paid_transport hp s k hk (below _ hpos hlt hmod)
  exact ⟨fun g => g.trans h.symm, fun c => c.trans h⟩

end Collatz.InverseContractionTower

#print axioms Collatz.InverseContractionTower.climbTower
#print axioms Collatz.InverseContractionTower.gTower
#print axioms Collatz.InverseContractionTower.companion_eq
#print axioms Collatz.InverseContractionTower.lower_admissible
#print axioms Collatz.InverseContractionTower.tower_identities
#print axioms Collatz.InverseContractionTower.paid_transport
#print axioms Collatz.InverseContractionTower.least_parent_reduction
