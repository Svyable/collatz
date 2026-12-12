/- Uniform b0-license obstruction (core-only, no imports).
   CoveredAdj is copied verbatim from PaidGlue.lean
   (Collatz.PrincipiaAdjacent.Covered). The adjacent reduction
   proves Profile (22 + 32*j) from CoveredAdj j + Profile (2 + 3*j);
   Q(b0) for b0 = 298 + 432*j is Profile (2 + 3*j). This file proves
   that reduction can never recurse / gate-free-close Q(b0):
   CoveredAdj j forces (2 + 3*j) % 32 ≠ 22, so 2 + 3*j is never of
   the form 22 + 32*t. No Collatz/Residual11/StepOn claim. -/

def CoveredAdj (j : Nat) : Prop :=
  j % 8 = 7 ∨
  j % 16 = 5 ∨
  j % 32 = 24 ∨
  j % 32 = 9 ∨
  j % 64 = 0 ∨
  j % 64 = 1 ∨
  j % 128 = 112 ∨
  j % 128 = 4 ∨
  j % 128 = 17 ∨
  j % 256 = 16 ∨
  j % 256 = 100 ∨
  j % 256 = 246 ∨
  j % 256 = 241

theorem coveredAdj_small_mod32_ne (j : Nat) (h : CoveredAdj j) :
    (2 + 3 * j) % 32 ≠ 22 := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega

theorem coveredAdj_small_ne_profile_form (j t : Nat) (h : CoveredAdj j) :
    2 + 3 * j ≠ 22 + 32 * t := by
  intro heq
  exact coveredAdj_small_mod32_ne j h (by omega)

#print axioms coveredAdj_small_mod32_ne
#print axioms coveredAdj_small_ne_profile_form
