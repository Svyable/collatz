import Collatz.Profile214

/-!
# Rank-free gate lifting

A bridge from the PP-0008 orbit-coalescence viewpoint to the Principia
one-family comparison. The source normalization is
https://github.com/PrincipiaMathOrg/collatz-low-clocks/blob/11eed2df36508618af4ec2a3df933af752e8d6d2/Collatz/Community/Ledger/OneFamilyNormalForm.lean
(Apache-2.0, Principia Collatz project). Here the arithmetic is independently
reconstructed in Svyable's shortcut map, without importing the external reduction.
No sparse-set membership, rank induction, or global convergence is assumed.
-/

namespace Collatz.GateLift

def Gate (P : ℕ → Prop) (k : ℕ) : Prop :=
  P (10 + 144 * k) ↔ P (89 + 1296 * k)

private theorem step_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    {x y : ℕ} (h : (x % 2 = 0 ∧ 2 * y = x) ∨
      (x % 2 = 1 ∧ 2 * y = 3 * x + 1)) : P x ↔ P y := by
  have e : collatzStep x = y := by
    unfold collatzStep
    split_ifs <;> omega
  simpa only [e] using hp x

/-- Both gates' lower arms reach the same affine value. -/
theorem lower_transport {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n)) (j : ℕ) :
    P (10 + 144 * (22 + 32 * j)) ↔ P (10 + 144 * (2 + 3 * j)) := by
  rw [show 10 + 144 * (22 + 32 * j) = 3178 + 4608 * j by omega,
      show 10 + 144 * (2 + 3 * j) = 298 + 432 * j by omega]
  calc
    P (3178 + 4608 * j) ↔ P (1589 + 2304 * j) := step_label hp (by omega)
    _ ↔ P (2384 + 3456 * j) := step_label hp (by omega)
    _ ↔ P (1192 + 1728 * j) := step_label hp (by omega)
    _ ↔ P (596 + 864 * j) := step_label hp (by omega)
    _ ↔ P (298 + 432 * j) := step_label hp (by omega)
    _ ↔ P (149 + 216 * j) := step_label hp (by omega)
    _ ↔ P (224 + 324 * j) := step_label hp (by omega)
    _ ↔ P (112 + 162 * j) := step_label hp (by omega)
    _ ↔ P (56 + 81 * j) := step_label hp (by omega)
    _ ↔ P (112 + 162 * j) := (step_label hp (x := (112 + 162 * j) ) (y := (56 + 81 * j)) (by omega)).symm
    _ ↔ P (224 + 324 * j) := (step_label hp (x := (224 + 324 * j) ) (y := (112 + 162 * j)) (by omega)).symm
    _ ↔ P (149 + 216 * j) := (step_label hp (x := (149 + 216 * j) ) (y := (224 + 324 * j)) (by omega)).symm
    _ ↔ P (298 + 432 * j) := (step_label hp (x := (298 + 432 * j) ) (y := (149 + 216 * j)) (by omega)).symm

/-- The upper arms reach the two adjacent integers. When those labels agree,
the upper arms agree, too. -/
theorem upper_transport {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n)) (j : ℕ)
    (adj : P (4525 + 6561 * j) ↔ P (4526 + 6561 * j)) :
    P (89 + 1296 * (22 + 32 * j)) ↔ P (89 + 1296 * (2 + 3 * j)) := by
  rw [show 89 + 1296 * (22 + 32 * j) = 28601 + 41472 * j by omega,
      show 89 + 1296 * (2 + 3 * j) = 2681 + 3888 * j by omega]
  calc
    P (28601 + 41472 * j) ↔ P (42902 + 62208 * j) := step_label hp (by omega)
    _ ↔ P (21451 + 31104 * j) := step_label hp (by omega)
    _ ↔ P (32177 + 46656 * j) := step_label hp (by omega)
    _ ↔ P (48266 + 69984 * j) := step_label hp (by omega)
    _ ↔ P (24133 + 34992 * j) := step_label hp (by omega)
    _ ↔ P (36200 + 52488 * j) := step_label hp (by omega)
    _ ↔ P (18100 + 26244 * j) := step_label hp (by omega)
    _ ↔ P (9050 + 13122 * j) := step_label hp (by omega)
    _ ↔ P (4525 + 6561 * j) := step_label hp (by omega)
    _ ↔ P (4526 + 6561 * j) := adj
    _ ↔ P (3017 + 4374 * j) := (step_label hp (x := (3017 + 4374 * j) ) (y := (4526 + 6561 * j)) (by omega)).symm
    _ ↔ P (2011 + 2916 * j) := (step_label hp (x := (2011 + 2916 * j) ) (y := (3017 + 4374 * j)) (by omega)).symm
    _ ↔ P (4022 + 5832 * j) := (step_label hp (x := (4022 + 5832 * j) ) (y := (2011 + 2916 * j)) (by omega)).symm
    _ ↔ P (2681 + 3888 * j) := (step_label hp (x := (2681 + 3888 * j) ) (y := (4022 + 5832 * j)) (by omega)).symm

/-- A gate can be transported in either direction along an actual adjacent
meeting. In particular, an unconditional smaller gate pays the larger one,
even when the smaller parent is outside the sparse set. -/
theorem gate_lift_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n)) (j : ℕ)
    (adj : P (4525 + 6561 * j) ↔ P (4526 + 6561 * j)) :
    Gate P (22 + 32 * j) ↔ Gate P (2 + 3 * j) := by
  unfold Gate
  exact iff_congr (lower_transport hp j) (upper_transport hp j adj)

/-- First unconditional lifted ray; source gate is k = 1239 mod 2048,
adjacent gate is j = 7 mod 8. -/
theorem profile_35062_mod_65536 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Gate P (35062 + 65536 * t) := by
  have hs : Gate P (2 + 3 * (1095 + 2048 * t)) := by
    rw [show 2 + 3 * (1095 + 2048 * t) = 1239 + 2048 * (1 + 3 * t) by omega]
    exact Collatz.Profile214.profile_1239_mod_2048 hp (1 + 3 * t)
  have ha : P (4525 + 6561 * (1095 + 2048 * t)) ↔
      P (4526 + 6561 * (1095 + 2048 * t)) := by
    rw [show 1095 + 2048 * t = 7 + 8 * (136 + 256 * t) by omega]
    exact Collatz.Profile214.adjacent_7_mod_8 hp (136 + 256 * t)
  have hg := (gate_lift_iff hp (1095 + 2048 * t) ha).mpr hs
  rw [show 22 + 32 * (1095 + 2048 * t) = 35062 + 65536 * t by omega] at hg
  exact hg

/-- Second unconditional lifted ray; source gate is k = 2775 mod 4096. -/
theorem profile_116982_mod_131072 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Gate P (116982 + 131072 * t) := by
  have hs : Gate P (2 + 3 * (3655 + 4096 * t)) := by
    rw [show 2 + 3 * (3655 + 4096 * t) = 2775 + 4096 * (2 + 3 * t) by omega]
    exact Collatz.Profile214.profile_2775_mod_4096 hp (2 + 3 * t)
  have ha : P (4525 + 6561 * (3655 + 4096 * t)) ↔
      P (4526 + 6561 * (3655 + 4096 * t)) := by
    rw [show 3655 + 4096 * t = 7 + 8 * (456 + 512 * t) by omega]
    exact Collatz.Profile214.adjacent_7_mod_8 hp (456 + 512 * t)
  have hg := (gate_lift_iff hp (3655 + 4096 * t) ha).mpr hs
  rw [show 22 + 32 * (3655 + 4096 * t) = 116982 + 131072 * t by omega] at hg
  exact hg

end Collatz.GateLift

#print axioms Collatz.GateLift.lower_transport
#print axioms Collatz.GateLift.upper_transport
#print axioms Collatz.GateLift.gate_lift_iff
#print axioms Collatz.GateLift.profile_35062_mod_65536
#print axioms Collatz.GateLift.profile_116982_mod_131072
