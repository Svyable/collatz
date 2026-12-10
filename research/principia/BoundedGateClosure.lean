import Collatz.Community.Ledger.OneFamilyNormalForm
import Collatz.Community.Ledger.OneFamilyStepBridge

/-! Candidate extension at upstream pin 11eed2df36508618af4ec2a3df933af752e8d6d2.
A bounded-clock finite derivation may discharge a gate by a direct meeting,
a rank-paid sparse leaf under the ORIGINAL wallet, or an adjacent meeting
whose smaller gate has its own derivation. No universal sparse transfer.
No claim of certification until the independent workflow passes. -/

namespace CollatzConjecture.BoundedGateClosure

def MeetWithin (clock x y : ℕ) : Prop :=
  ∃ a b : ℕ, a ≤ clock ∧ b ≤ clock ∧
    shortcutStep^[a] x = shortcutStep^[b] y

private theorem label_iter {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (a : ℕ) :
    ∀ x, P x ↔ P (shortcutStep^[a] x) := by
  induction a with
  | zero => intro x; exact Iff.rfl
  | succ a ih =>
    intro x
    rw [Function.iterate_succ_apply]
    exact (hp x).trans (ih _)

theorem meet_sound {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {clock x y : ℕ}
    (h : MeetWithin clock x y) : P x ↔ P y := by
  obtain ⟨a, b, _, _, hm⟩ := h
  have l := label_iter hp a x
  rw [hm] at l
  exact l.trans (label_iter hp b y).symm

/-- Every sparse leaf is paid relative to the original sparse parent B,
not relative to the intermediate (possibly nonsparse) gate. -/
inductive Closed (clock B : ℕ) : ℕ → Prop where
  | direct (c : ℕ) (h : MeetWithin clock c (9 * c - 1)) :
      Closed clock B c
  | sparse (c : ℕ) (hs : TriplingMersenneSupport.S c) (hlt : c < B) :
      Closed clock B c
  | adjacent (j : ℕ) (small : Closed clock B (10 + 144 * (2 + 3 * j)))
      (h : MeetWithin clock (4525 + 6561 * j) (4526 + 6561 * j)) :
      Closed clock B (10 + 144 * (22 + 32 * j))

theorem closed_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {clock B c : ℕ} (hB : TriplingMersenneSupport.S B)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B)
    (h : Closed clock B c) : P c ↔ P (9 * c - 1) := by
  induction h with
  | direct c h => exact meet_sound hp h
  | sparse c hs hlt => exact OneFamilyStepBridge.q_of_sparse_below hB hs hlt below
  | adjacent j small h ih =>
    exact (OneFamilyNormalForm.adjacent hp j ih).mpr (meet_sound hp h)

def Covered (clock B : ℕ) : Prop := Closed clock B B

theorem covered_step (clock : ℕ) : OneFamilyResidual.StepOn (Covered clock) := by
  intro P hp B pB hS hC below
  exact closed_sound hp hS below hC

def ResidualClosed (clock B : ℕ) : Prop :=
  OneFamilyStepBridge.Residual11 B ∧ ¬ Covered clock B

theorem off_residual_closed (clock : ℕ) :
    OneFamilyResidual.StepOn (fun B => ¬ ResidualClosed clock B) := by
  intro P hp B pB hS hoff below
  by_cases h11 : OneFamilyStepBridge.Residual11 B
  · have hc : Covered clock B := by
      by_contra hn
      exact hoff ⟨h11, hn⟩
    exact covered_step clock P hp B pB hS hc below
  · exact OneFamilyStepBridge.off_residual11 P hp B pB hS h11 below

/-- Correct reduction direction: proving StepOn of the remaining class
suffices to prove unrestricted positive-integer termination. -/
theorem collatz_iff_stepOn_residual_closed (clock : ℕ) :
    (∀ n, 0 < n → ReachesOne n) ↔
      OneFamilyResidual.StepOn (ResidualClosed clock) :=
  OneFamilyResidual.collatz_iff_stepOn_residual (off_residual_closed clock)

#print axioms meet_sound
#print axioms closed_sound
#print axioms covered_step
#print axioms off_residual_closed
#print axioms collatz_iff_stepOn_residual_closed

end CollatzConjecture.BoundedGateClosure
