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

namespace CollatzConjecture.PP0008Collapse

/-- Effective two-clock meeting predicate, including unequal clocks. -/
def Meet64 (x y : ℕ) : Prop :=
  ∃ a b : ℕ, a ≤ 64 ∧ b ≤ 64 ∧
    shortcutStep^[a] x = shortcutStep^[b] y

private theorem label_iter {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (a x : ℕ) :
    P x ↔ P (shortcutStep^[a] x) := by
  induction a generalizing x with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply]
    exact (hp x).trans (ih _)

theorem meet64_label {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {x y : ℕ}
    (h : Meet64 x y) : P x ↔ P y := by
  obtain ⟨a, b, _, _, he⟩ := h
  have l := label_iter hp a x
  have r := label_iter hp b y
  rw [he] at l
  exact l.trans r.symm

def Collapse64 (B : ℕ) : Prop :=
  Meet64 B (9 * B - 1) ∨
  ∃ j : ℕ, B = 10 + 144 * (22 + 32 * j) ∧
    Meet64 (4525 + 6561 * j) (4526 + 6561 * j) ∧
    (TriplingMersenneSupport.S (10 + 144 * (2 + 3 * j)) ∨
      Meet64 (10 + 144 * (2 + 3 * j))
        (9 * (10 + 144 * (2 + 3 * j)) - 1))

theorem collapse64_step : OneFamilyResidual.StepOn Collapse64 := by
  intro P hp B pB hS hC below
  rcases hC with direct | ⟨j, rfl, adj, pay⟩
  · exact meet64_label hp direct
  · have small : P (10 + 144 * (2 + 3 * j)) ↔
        P (9 * (10 + 144 * (2 + 3 * j)) - 1) := by
      rcases pay with hs | hm
      · have lt : 10 + 144 * (2 + 3 * j) <
            10 + 144 * (22 + 32 * j) := by omega
        exact OneFamilyStepBridge.q_of_sparse_below hS hs lt below
      · exact meet64_label hp hm
    exact (OneFamilyNormalForm.adjacent hp j small).mpr (meet64_label hp adj)

def Residual13 (B : ℕ) : Prop :=
  PP0008Adjacent.Residual12 B ∧ ¬ Collapse64 B

theorem off_residual13 : OneFamilyResidual.StepOn (fun B => ¬ Residual13 B) := by
  intro P hp B pB hS hoff below
  by_cases h12 : PP0008Adjacent.Residual12 B
  · have hc : Collapse64 B := by
      by_contra hn
      exact hoff ⟨h12, hn⟩
    exact collapse64_step P hp B pB hS hc below
  · exact PP0008Adjacent.off_residual12 P hp B pB hS h12 below

theorem collatz_iff_stepOn_residual13 :
    (∀ n, 0 < n → ReachesOne n) ↔ OneFamilyResidual.StepOn Residual13 :=
  OneFamilyResidual.collatz_iff_stepOn_residual off_residual13

#print axioms meet64_label
#print axioms collapse64_step
#print axioms off_residual13
#print axioms collatz_iff_stepOn_residual13

end CollatzConjecture.PP0008Collapse

namespace CollatzConjecture.PP0008Cross
open PP0008Collapse

/-- A whole earlier sparse gate can be transported along two ordinary
orbit meetings, with independent clocks on all four arms. -/
def CrossPaid (B : ℕ) : Prop :=
  ∃ c : ℕ, c < B ∧ TriplingMersenneSupport.S c ∧
    Meet64 B c ∧ Meet64 (9 * B - 1) (9 * c - 1)

theorem cross_paid_step : OneFamilyResidual.StepOn CrossPaid := by
  intro P hp B pB hS hC below
  obtain ⟨c, lt, hs, lo, hi⟩ := hC
  have q := OneFamilyStepBridge.q_of_sparse_below hS hs lt below
  exact (meet64_label hp lo).trans (q.trans (meet64_label hp hi).symm)

def Residual14 (B : ℕ) : Prop :=
  PP0008Collapse.Residual13 B ∧ ¬ CrossPaid B

theorem off_residual14 : OneFamilyResidual.StepOn (fun B => ¬ Residual14 B) := by
  intro P hp B pB hS hoff below
  by_cases h13 : PP0008Collapse.Residual13 B
  · have hc : CrossPaid B := by
      by_contra hn
      exact hoff ⟨h13, hn⟩
    exact cross_paid_step P hp B pB hS hc below
  · exact PP0008Collapse.off_residual13 P hp B pB hS h13 below

theorem collatz_iff_stepOn_residual14 :
    (∀ n, 0 < n → ReachesOne n) ↔ OneFamilyResidual.StepOn Residual14 :=
  OneFamilyResidual.collatz_iff_stepOn_residual off_residual14

#print axioms cross_paid_step
#print axioms off_residual14
#print axioms collatz_iff_stepOn_residual14

end CollatzConjecture.PP0008Cross
