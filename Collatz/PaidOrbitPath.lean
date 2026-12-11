import Collatz.PaidConnectivity

/-! Connects finite interval payment to the existing paid connectivity layer.
No Residual11 certificate, upstream import, or termination claim. -/
namespace Collatz.PaidOrbitPath

open Collatz.PaidConnectivity

def profileRight (c : Nat) : Nat := 9 * c - 1

/-- Two clocks are independent. Their meeting creates a path without using a paid edge. -/
def run (T : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => run T k (T x)

theorem to_iterate (T : Nat → Nat) (Paid : Nat → Nat → Prop) (k : Nat) (x : Nat) :
    Reach T Paid x (run T k x) := by
  induction k generalizing x with
  | zero => exact Reach.refl x
  | succ k ih => exact Reach.trans (Reach.orbit x) (ih (T x))

theorem of_meeting {T : Nat → Nat} {Paid : Nat → Nat → Prop} {i j : Nat} {x y : Nat}
    (h : run T i x = run T j y) : Reach T Paid x y := by
  have left := to_iterate T Paid i x
  rw [h] at left
  exact Reach.trans left (Reach.symm (to_iterate T Paid j y))

/-- Apart from Below's comparisons, the pinned StepBridge proves labels in
its cheap interval. Treat these as separate edges, not as Term hypotheses. -/
def SparsePaid (V : Nat → Nat) (b x y : Nat) : Prop :=
  Paid (fun c => c % 144 = 10) V b x y ∨
    (0 < x ∧ 196609 * x ≤ b ∧ y = 1)

theorem discharge_sparse {T : Nat → Nat} {V : Nat → Nat} {P : Nat → Prop}
    {b : Nat} (inv : ∀ n, P n ↔ P (T n))
    (below : ∀ c, 0 < c → c % 144 = 10 → V c < V b → (P c ↔ P (profileRight c)))
    (labels : ∀ x, 0 < x → 196609 * x ≤ b → (P x ↔ P 1))
    (certificate : Reach T (SparsePaid V b) b (profileRight b)) :
    P b ↔ P (profileRight b) := by
  apply sound inv _ certificate
  intro x y h
  rcases h with h | h
  · obtain ⟨hpos, hprof, hrank, rfl⟩ := h
    exact below x hpos hprof hrank
  · rw [h.2.2]
    exact labels x h.1 h.2.1

/-- The two hrep witnesses can be different. Only their interval payment is shared.
This theorem does not construct hblock or hrep. -/
theorem recover_from_interval {T : Nat → Nat} {Paid : Nat → Nat → Prop}
    {N x y r s i j k l : Nat}
    (hblock : ∀ n, 0 < n → n ≤ N → Reach T Paid n 1)
    (pr : 0 < r) (lr : r ≤ N) (ps : 0 < s) (ls : s ≤ N)
    (left : run T i x = run T j r) (right : run T k y = run T l s) :
    Reach T Paid x y := by
  exact Reach.trans (of_meeting left)
    (Reach.trans (hblock r pr lr)
      (Reach.symm (Reach.trans (of_meeting right) (hblock s ps ls))))

/-- The sufficient arithmetic obligation for the profile. The lower-interval labels
are explicitly derived from Below, not built into the goal as termination. -/
theorem stepOn_of_certificates
    (T : Nat → Nat) (V : Nat → Nat) (S R : Nat → Prop)
    (labelsFromBelow : ∀ (P : Nat → Prop), (∀ n, P n ↔ P (T n)) →
      ∀ b, 0 < b → S b →
      (∀ c, 0 < c → c % 144 = 10 → V c < V b → (P c ↔ P (profileRight c))) →
      ∀ x, 0 < x → 196609 * x ≤ b → (P x ↔ P 1))
    (cert : ∀ b, 0 < b → S b → R b → Reach T (SparsePaid V b) b (profileRight b)) :
    ∀ (P : Nat → Prop), (∀ n, P n ↔ P (T n)) →
      ∀ b, 0 < b → S b → R b →
      (∀ c, 0 < c → c % 144 = 10 → V c < V b → (P c ↔ P (profileRight c))) →
      (P b ↔ P (profileRight b)) := by
  intro P inv b pos sparse residual below
  exact discharge_sparse inv below (labelsFromBelow P inv b pos sparse below)
    (cert b pos sparse residual)

end Collatz.PaidOrbitPath

#print axioms Collatz.PaidOrbitPath.of_meeting
#print axioms Collatz.PaidOrbitPath.discharge_sparse
#print axioms Collatz.PaidOrbitPath.recover_from_interval
#print axioms Collatz.PaidOrbitPath.stepOn_of_certificates

