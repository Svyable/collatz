import Collatz.Community.Ledger.OneFamilyStepBridge
import Collatz.Community.Ledger.OneFamilyNormalForm

/-! MUSE: exact request-frontier payment, not a universal blocker-free claim.
Pinned upstream 11eed2df36508618af4ec2a3df933af752e8d6d2.
Candidate Lean port; compilation and transitive axiom audit required. -/
namespace CollatzConjecture.PP0008Frontier
open TriplingOneFamilySparseRequests

def BlockingSource (B n : ℕ) : Prop :=
  1 < n ∧ drops n (Nat.size n) n = false ∧
    ∃ r ∈ TriplingMersenneSupport.paperRequests, ∃ t,
      source r t = n ∧ B ≤ parent r t

def Clear (B N : ℕ) : Prop :=
  ∀ n, 0 < n → n ≤ N → ¬ BlockingSource B n

theorem labels_of_frontier {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B N n : ℕ} (hB : TriplingMersenneSupport.S B)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B)
    (clear : Clear B N) (pn : 0 < n) (hn : n ≤ N) : P n ↔ P 1 := by
  apply TriplingAffineRoute.initial_segment_of_integer_descent (N:=N) ?_ n pn hn
  intro x hx le
  cases test : drops x (Nat.size x) x with
  | true => exact drops_sound hp x _ _ test
  | false =>
    apply OneFamilyPaperSourceRule.sourceRule_paperRequests P hp x (by omega)
    intro r mem t src
    obtain ⟨stride, h⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds r mem
    obtain ⟨pos, profile, _⟩ := h t
    have hit : sparse Nat.size TriplingMersenneSupport.paperRequests (parent r t) = true :=
      sparse_of_request mem stride profile (by simpa only [src] using test)
    have lt : parent r t < B := by
      by_contra hlt
      exact clear x (by omega) le ⟨by omega, test, r, mem, t, src, by omega⟩
    exact OneFamilyStepBridge.q_of_sparse_below hB hit lt below

def Meet (x y : ℕ) : Prop :=
  ∃ a b : ℕ, shortcutStep^[a] x = shortcutStep^[b] y

def PaidRep (N x : ℕ) : Prop :=
  ∃ z : ℕ, 0 < z ∧ z ≤ N ∧ Meet x z

theorem iter_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (a x : ℕ) : P x ↔ P (shortcutStep^[a] x) := by
  induction a generalizing x with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply]
    exact (hp x).trans (ih _)

theorem meet_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {x y : ℕ} (h : Meet x y) : P x ↔ P y := by
  obtain ⟨a, b, eq⟩ := h
  have l := iter_label hp a x
  rw [eq] at l
  exact l.trans (iter_label hp b y).symm

theorem paid_rep_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B N x : ℕ} (hB : TriplingMersenneSupport.S B)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B)
    (clear : Clear B N) (rep : PaidRep N x) : P x ↔ P 1 := by
  obtain ⟨z, pz, le, h⟩ := rep
  exact (meet_label hp h).trans (labels_of_frontier hp hB below clear pz le)

theorem small_of_frontier {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B N j : ℕ} (hB : TriplingMersenneSupport.S B)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B)
    (clear : Clear B N) (l : PaidRep N (56 + 81*j))
    (r : PaidRep N (4526 + 6561*j)) :
    P (10+144*(2+3*j)) ↔ P (9*(10+144*(2+3*j))-1) := by
  have hl := iter_label hp 4 (10+144*(2+3*j))
  have hr := iter_label hp 4 (89+1296*(2+3*j))
  rw [OneFamilyNormalForm.norm_left,
    show 2+27*(2+3*j)=56+81*j by omega] at hl
  rw [OneFamilyNormalForm.norm_right,
    show 152+2187*(2+3*j)=4526+6561*j by omega] at hr
  rw [show 9*(10+144*(2+3*j))-1=89+1296*(2+3*j) by omega]
  exact (hl.trans (paid_rep_label hp hB below clear l)).trans
    (hr.trans (paid_rep_label hp hB below clear r)).symm

def FrontierAdjacent (B : ℕ) : Prop :=
  ∃ j N : ℕ, B = 10+144*(22+32*j) ∧ Clear B N ∧
    PaidRep N (56+81*j) ∧ PaidRep N (4526+6561*j) ∧
    Meet (4525+6561*j) (4526+6561*j)

theorem frontier_adjacent_step : OneFamilyResidual.StepOn FrontierAdjacent := by
  intro P hp B pB hB h below
  obtain ⟨j,N,rfl,clear,l,r,adj⟩ := h
  exact (OneFamilyNormalForm.adjacent hp j
    (small_of_frontier hp hB below clear l r)).mpr (meet_label hp adj)

def ResidualFrontier (B : ℕ) : Prop :=
  OneFamilyStepBridge.Residual11 B ∧ ¬ FrontierAdjacent B

theorem off_residual_frontier :
    OneFamilyResidual.StepOn (fun c => ¬ ResidualFrontier c) := by
  intro P hp B pB hB h below
  by_cases h11 : OneFamilyStepBridge.Residual11 B
  · have hf : FrontierAdjacent B := by
      by_contra hn
      exact h ⟨h11,hn⟩
    exact frontier_adjacent_step P hp B pB hB hf below
  · exact OneFamilyStepBridge.off_residual11 P hp B pB hB h11 below

theorem collatz_iff_stepOn_residual_frontier :
    (∀ n, 0 < n → ReachesOne n) ↔ OneFamilyResidual.StepOn ResidualFrontier :=
  OneFamilyResidual.collatz_iff_stepOn_residual off_residual_frontier

#print axioms labels_of_frontier
#print axioms paid_rep_label
#print axioms small_of_frontier
#print axioms frontier_adjacent_step
#print axioms off_residual_frontier
#print axioms collatz_iff_stepOn_residual_frontier
end CollatzConjecture.PP0008Frontier
