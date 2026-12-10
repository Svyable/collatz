import Collatz.Engine

/-!
# Certified partial identities for the shortcut Collatz map

These are unconditional identities about the map, **not** a proof that
every positive integer reaches one. No external conjecture is an axiom.
The open even-valuation second-meeting and cycle/divergence obligations
remain in ENGINE.md.
-/

namespace Collatz

/-- The rational G-chain is conjugate to multiplication by 9/8 under
the translation x ↦ x + 5. -/
theorem gChainRat_shift (x : ℚ) :
    gChainRat x + 5 = (9 / 8 : ℚ) * (x + 5) := by
  unfold gChainRat
  ring

/-- Discharge the existing universal G-chain statement, with no conditions
on the rational starting value or chain length. -/
theorem gChainStatement_proved : gChainStatement := by
  intro x n
  induction n with
  | zero =>
      simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', gChainRat_shift, ih, pow_succ]
      ring

/-- The first step of the odd bridge: for any natural m, 4m+1 is odd. -/
theorem step_four_mul_add_one (m : ℕ) :
    collatzStep (4 * m + 1) = 6 * m + 2 := by
  unfold collatzStep
  split_ifs <;> omega

/-- A second shortcut step halves the resulting even number. -/
theorem step_six_mul_add_two (m : ℕ) :
    collatzStep (6 * m + 2) = 3 * m + 1 := by
  unfold collatzStep
  split_ifs <;> omega

/-- A local orbit meeting valid for every odd m; it is independent of
any assumption that the full Collatz conjecture holds. -/
theorem odd_shortcut_bridge (m : ℕ) (hm : m % 2 = 1) :
    collatzStep^[3] (4 * m + 1) = collatzStep m := by
  change collatzStep (collatzStep (collatzStep (4 * m + 1))) = collatzStep m
  rw [step_four_mul_add_one, step_six_mul_add_two]
  unfold collatzStep
  split_ifs <;> omega

/-- An obstruction to simply reusing the odd bridge at an even-valuation
exit. For every odd m, the three-step image of 2m+1 is strictly ABOVE T(m),
so it cannot equal that target. This does not rule out later meetings or
other witnesses; it rejects only this proposed immediate identity. -/
theorem even_exit_naive_bridge_obstruction (m : ℕ) (hm : m % 2 = 1) :
    collatzStep m < collatzStep^[3] (2 * m + 1) := by
  change collatzStep m <
    collatzStep (collatzStep (collatzStep (2 * m + 1)))
  have h1 : collatzStep (2 * m + 1) = 3 * m + 2 := by
    unfold collatzStep
    split_ifs <;> omega
  have h2 : collatzStep (3 * m + 2) = (9 * m + 7) / 2 := by
    unfold collatzStep
    split_ifs <;> omega
  rw [h1, h2]
  unfold collatzStep
  split_ifs <;> omega

end Collatz

#print axioms Collatz.gChainStatement_proved
#print axioms Collatz.odd_shortcut_bridge
#print axioms Collatz.even_exit_naive_bridge_obstruction
