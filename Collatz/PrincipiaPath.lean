import Collatz.PaidConnectivity

/-! A small certificate checker for rank-paid paths. Search is untrusted.
A meet edge must check the two actual iterates. A gate edge must check
its endpoint orientation and be funded by the supplied paid predicate.
The soundness theorem never assumes that an unpaid comparison holds. -/

namespace Collatz.PrincipiaPath

def Q (P : ℕ → Prop) (c : ℕ) : Prop := P c ↔ P (9*c-1)

inductive Edge where
  | meet (target leftClock rightClock : ℕ)
  | up (parent : ℕ)
  | down (parent : ℕ)
deriving Repr

def Edge.dest : Edge → ℕ
  | .meet y _ _ => y
  | .up c => 9*c-1
  | .down c => c

def Edge.check (paid : ℕ → Bool) (x : ℕ) : Edge → Bool
  | .meet y i j => decide (collatzStep^[i] x = collatzStep^[j] y)
  | .up c => decide (x=c) && paid c
  | .down c => decide (x=9*c-1) && paid c

def checkPath (paid : ℕ → Bool) : ℕ → List Edge → ℕ → Bool
  | x, [], y => decide (x=y)
  | x, e::es, y => e.check paid x && checkPath paid e.dest es y

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    (i x : ℕ) : P x ↔ P (collatzStep^[i] x) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    exact (hp x).trans (ih _)

theorem edge_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    {paid : ℕ → Bool} (fund : ∀ c, paid c = true → Q P c)
    {x : ℕ} {e : Edge} (ok : e.check paid x = true) : P x ↔ P e.dest := by
  cases e with
  | meet y i j =>
    have h : collatzStep^[i] x = collatzStep^[j] y := by
      simpa [Edge.check] using ok
    change P x ↔ P y
    have hx := label hp i x
    rw [h] at hx
    exact hx.trans (label hp j y).symm
  | up c =>
    simp only [Edge.check, Bool.and_eq_true, decide_eq_true_eq] at ok
    change P x ↔ P (9*c-1)
    rw [ok.1]
    exact fund c ok.2
  | down c =>
    simp only [Edge.check, Bool.and_eq_true, decide_eq_true_eq] at ok
    change P x ↔ P c
    rw [ok.1]
    exact (fund c ok.2).symm

theorem path_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    {paid : ℕ → Bool} (fund : ∀ c, paid c = true → Q P c)
    (es : List Edge) {x y : ℕ} (ok : checkPath paid x es y = true) : P x ↔ P y := by
  induction es generalizing x with
  | nil =>
    have eq : x=y := by simpa [checkPath] using ok
    rw [eq]
  | cons e es ih =>
    simp only [checkPath, Bool.and_eq_true] at ok
    exact (edge_sound hp fund ok.1).trans (ih ok.2)

/-- A certificate may use exactly the supplied lower sparse gates. -/
theorem paid_path {P S : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    (B : ℕ) (gates : List ℕ) (es : List Edge)
    (eligible : ∀ c ∈ gates, 0<c ∧ c<B ∧ S c)
    (below : ∀ c, 0<c → S c → c<B → Q P c)
    (ok : checkPath (fun c => decide (c ∈ gates)) B es (9*B-1) = true) :
    Q P B := by
  apply path_sound hp ?_ es ok
  intro c hc
  have mem : c ∈ gates := of_decide_eq_true hc
  obtain ⟨pos,lt,hit⟩ := eligible c mem
  exact below c pos hit lt

/-- Explicit source-coordinate witness, independent of upstream data loading. -/
def survives (x : ℕ) : Prop :=
  ∀ i ≤ Nat.size x, x ≤ collatzStep^[i] x

structure Certificate where
  parent : ℕ
  gates : List ℕ
  edges : List Edge

def Certificate.check (c : Certificate) : Bool :=
  c.gates.all (fun g => decide (0<g ∧ g<c.parent)) &&
    checkPath (fun g => decide (g ∈ c.gates)) c.parent c.edges (9*c.parent-1)

theorem Certificate.sound {P S : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (c : Certificate)
    (hs : ∀ g ∈ c.gates, S g)
    (below : ∀ g, 0<g → S g → g<c.parent → Q P g)
    (ok : c.check = true) : Q P c.parent := by
  have both : c.gates.all (fun g => decide (0<g ∧ g<c.parent)) = true ∧
      checkPath (fun g => decide (g ∈ c.gates)) c.parent c.edges (9*c.parent-1) = true := by
    simpa only [Certificate.check, Bool.and_eq_true] using ok
  apply paid_path hp c.parent c.gates c.edges ?_ below both.2
  intro g hg
  have bounds : 0<g ∧ g<c.parent :=
    of_decide_eq_true (List.all_eq_true.mp both.1 g hg)
  exact ⟨bounds.1, bounds.2, hs g hg⟩

/-- Connect the executable checker to the exact connectivity formulation
already in PaidConnectivity. Eligibility uses the original rank, not a
new rank introduced by the search. -/
theorem Certificate.to_rank_reach (c : Certificate)
    (admitted : ℕ → Prop) (rank : ℕ → ℕ)
    (eligible : ∀ g ∈ c.gates, admitted g ∧ rank g < rank c.parent)
    (ok : c.check = true) :
    Collatz.PaidConnectivity.Reach collatzStep
      (Collatz.PaidConnectivity.Paid admitted rank c.parent)
      c.parent (9*c.parent-1) := by
  apply (Collatz.PaidConnectivity.iff_rank_comparison admitted rank c.parent).mpr
  intro P hp below
  exact c.sound hp eligible (fun g pos h _ => below g pos h.1 h.2) ok

end Collatz.PrincipiaPath

#print axioms Collatz.PrincipiaPath.path_sound
#print axioms Collatz.PrincipiaPath.paid_path

#print axioms Collatz.PrincipiaPath.Certificate.sound

#print axioms Collatz.PrincipiaPath.Certificate.to_rank_reach
