import Collatz.Community.Ledger.OneFamilyNormalForm
import Collatz.Community.Ledger.OneFamilyStepBridge

/-! A rank-paid adjacent coalescence criterion for the pinned Principia
reduction. Independent extension; no proof of the remaining premise. -/
namespace CollatzConjecture.PP0008Adjacent

def AdjacentPaid (B : ℕ) : Prop :=
  ∃ j a b : ℕ,
    B = 10 + 144 * (22 + 32 * j) ∧
    TriplingMersenneSupport.S (10 + 144 * (2 + 3 * j)) ∧
    shortcutStep^[a] (4525 + 6561 * j) =
      shortcutStep^[b] (4526 + 6561 * j)

private theorem labels {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (a x : ℕ) :
    P x ↔ P (shortcutStep^[a] x) := by
  induction a generalizing x with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply]
    exact (hp x).trans (ih _)

theorem adjacent_paid_step : OneFamilyResidual.StepOn AdjacentPaid := by
  intro P hp B pB hS hC below
  obtain ⟨j, a, b, rfl, hs, hm⟩ := hC
  have lt : 10 + 144 * (2 + 3 * j) < 10 + 144 * (22 + 32 * j) := by omega
  have small := OneFamilyStepBridge.q_of_sparse_below hS hs lt below
  have left := labels hp a (4525 + 6561 * j)
  have right := labels hp b (4526 + 6561 * j)
  rw [hm] at left
  exact (OneFamilyNormalForm.adjacent hp j small).mpr (left.trans right.symm)

def Residual12 (B : ℕ) : Prop :=
  OneFamilyStepBridge.Residual11 B ∧ ¬ AdjacentPaid B

theorem off_residual12 : OneFamilyResidual.StepOn (fun B => ¬ Residual12 B) := by
  intro P hp B pB hS hoff below
  by_cases h11 : OneFamilyStepBridge.Residual11 B
  · have ha : AdjacentPaid B := by
      by_contra hn
      exact hoff ⟨h11, hn⟩
    exact adjacent_paid_step P hp B pB hS ha below
  · exact OneFamilyStepBridge.off_residual11 P hp B pB hS h11 below

theorem collatz_iff_stepOn_residual12 :
    (∀ n, 0 < n → ReachesOne n) ↔ OneFamilyResidual.StepOn Residual12 :=
  OneFamilyResidual.collatz_iff_stepOn_residual off_residual12

#print axioms adjacent_paid_step
#print axioms off_residual12
#print axioms collatz_iff_stepOn_residual12

end CollatzConjecture.PP0008Adjacent
