import Collatz.Engine

/-!
# One-sided midpoint bridges and priced multiplication gates

The latent bridge: an invariant predicate can be propagated from a smaller
integer by a one-sided implication; a global equivalence of orbit labels
is not required. The midpoint transport connects PP-0008's progression
to this propagation. Independently, two multiplicative gates suffice at
explicit smaller-origin prices, including a bounded equivalence.

Source: research/DEFECT-SCALE-LOCALIZATION.md at b36fe23e895ea73869dd1573763cea871be50192,
and PP-0008's midpoint transport. No external reduction is assumed.
Certification is contingent on kernel build and axiom audit.
-/
namespace Collatz.DefectBridge

def Invariant (P : ℕ → Prop) : Prop := ∀ n, P n ↔ P (collatzStep n)

def Mid (P : ℕ → Prop) (n : ℕ) : Prop := P n → P (2*n+1)

def Bridge (P : ℕ → Prop) (z : ℕ) : Prop := P z → P (6*z+1)

private theorem step_label {P : ℕ → Prop} (hp : Invariant P)
    {a b : ℕ} (h : collatzStep a = b) : P a ↔ P b := by
  rw [← h]
  exact hp a

private theorem half_label {P : ℕ → Prop} (hp : Invariant P) (n : ℕ) :
    P (2*n) ↔ P n := by
  apply step_label hp
  unfold collatzStep
  split_ifs <;> omega

private theorem quarter_label {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    P (4*t+1) ↔ P (3*t+1) := by
  calc
    P (4*t+1) ↔ P (6*t+2) := by
      apply step_label hp
      unfold collatzStep
      split_ifs <;> omega
    _ ↔ P (3*t+1) := by
      apply step_label hp
      unfold collatzStep
      split_ifs <;> omega

/-- One odd shortcut step transports the one-sided midpoint implication. -/
theorem mid_odd_transport {P : ℕ → Prop} (hp : Invariant P)
    (n : ℕ) (ho : n % 2 = 1) : Mid P n ↔ Mid P (collatzStep n) := by
  have he : collatzStep (2*n+1) = 2*collatzStep n+1 := by
    unfold collatzStep
    split_ifs <;> omega
  have hleft := hp n
  have hright := step_label hp he
  unfold Mid
  exact ⟨fun h hn => hright.mp (h (hleft.mpr hn)),
    fun h hn => hright.mpr (h (hleft.mp hn))⟩

private theorem mid_pair {P : ℕ → Prop} (hp : Invariant P)
    {b : ℕ} (hb : 0 < b) : Mid P (2*b-1) ↔ Mid P (3*b-1) := by
  have hs : collatzStep (2*b-1) = 3*b-1 := by
    unfold collatzStep
    split_ifs <;> omega
  simpa only [hs] using mid_odd_transport hp (2*b-1) (by omega)

theorem mid_two {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Mid P (4*t+2) := by
  have hl : P (4*t+2) ↔ P (3*t+2) := by
    calc
      P (4*t+2) ↔ P (2*t+1) := by
        apply step_label hp
        unfold collatzStep
        split_ifs <;> omega
      _ ↔ P (3*t+2) := by
        apply step_label hp
        unfold collatzStep
        split_ifs <;> omega
  have hr : P (8*t+5) ↔ P (3*t+2) := by
    calc
      P (8*t+5) ↔ P (12*t+8) := by
        apply step_label hp
        unfold collatzStep
        split_ifs <;> omega
      _ ↔ P (6*t+4) := by
        apply step_label hp
        unfold collatzStep
        split_ifs <;> omega
      _ ↔ P (3*t+2) := by
        apply step_label hp
        unfold collatzStep
        split_ifs <;> omega
  unfold Mid
  rw [show 2*(4*t+2)+1 = 8*t+5 by omega]
  exact fun h => hr.mpr (hl.mp h)

theorem mid_four {P : ℕ → Prop} (hp : Invariant P) (z : ℕ) :
    Mid P (4*z) ↔ Bridge P z := by
  have hl : P (4*z) ↔ P z := by
    calc
      P (4*z) ↔ P (2*z) := by
        apply step_label hp
        unfold collatzStep
        split_ifs <;> omega
      _ ↔ P z := half_label hp z
  have hr : P (8*z+1) ↔ P (6*z+1) := by
    calc
      P (8*z+1) ↔ P (12*z+2) := by
        apply step_label hp
        unfold collatzStep
        split_ifs <;> omega
      _ ↔ P (6*z+1) := by
        apply step_label hp
        unfold collatzStep
        split_ifs <;> omega
  unfold Mid Bridge
  rw [show 2*(4*z)+1 = 8*z+1 by omega]
  exact ⟨fun h hz => hr.mp (h (hl.mpr hz)),
    fun h hz => hr.mpr (h (hl.mp hz))⟩

private theorem odd_end {P : ℕ → Prop} (hp : Invariant P)
    (hg : ∀ z, z % 3 = 2 → Bridge P z)
    (x : ℕ) (hx : 0 < x) (ho : x % 2 = 1) (h3 : x % 3 = 0) :
    Mid P (x-1) := by
  by_cases h4 : (x-1) % 4 = 0
  · let z := (x-1)/4
    have he : x-1 = 4*z := by dsimp [z]; omega
    have hz : z % 3 = 2 := by omega
    rw [he]
    exact (mid_four hp z).mpr (hg z hz)
  · let t := (x-1)/4
    have he : x-1 = 4*t+2 := by dsimp [t]; omega
    rw [he]
    exact mid_two hp t

/-- Induction on the unprocessed factor a (rather than on the growing
orbit value) proves the arbitrary-length odd-run transport. -/
private theorem mid_product {P : ℕ → Prop} (hp : Invariant P)
    (hg : ∀ z, z % 3 = 2 → Bridge P z) (a : ℕ) :
    ∀ c : ℕ, 0 < a → 0 < c → c % 2 = 1 → c % 3 = 0 →
      Mid P (a*c-1) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro c ha hc hc2 hc3
    by_cases he : a % 2 = 0
    · let b := a/2
      have hb : 0 < b := by dsimp [b]; omega
      have hba : b < a := by dsimp [b]; omega
      have hab : a = 2*b := by dsimp [b]; omega
      have hprod : a*c = 2*(b*c) := by rw [hab]; ring
      have hnext : 3*(b*c) = b*(3*c) := by ring
      rw [hprod]
      apply (mid_pair hp (Nat.mul_pos hb hc)).mpr
      rw [hnext]
      exact ih b hba (3*c) hb (by omega) (by omega) (by omega)
    · have h2 : (a*c) % 2 = 1 := by
        rw [Nat.mul_mod, show a % 2 = 1 by omega, hc2]
        decide
      have h3 : (a*c) % 3 = 0 := by rw [Nat.mul_mod, hc3]; simp
      exact odd_end hp hg (a*c) (Nat.mul_pos ha hc) h2 h3

/-- No uniform bound on the odd-run length is assumed. -/
theorem odd_mid_of_bridge {P : ℕ → Prop} (hp : Invariant P)
    (hg : ∀ z, z % 3 = 2 → Bridge P z)
    (n : ℕ) (ho : n % 2 = 1) : Mid P n := by
  let a := (n+1)/2
  have ha : 0 < a := by dsimp [a]; omega
  have hn : n = 2*a-1 := by dsimp [a]; omega
  rw [hn]
  apply (mid_pair hp ha).mpr
  have h : Mid P (a*3-1) := mid_product hp hg a 3 ha (by decide) (by decide) (by decide)
  simpa only [Nat.mul_comm a 3] using h

/-- One-sided PP-0008 gates suffice for every invariant predicate true at 1. -/
theorem all_of_bridge {P : ℕ → Prop} (hp : Invariant P) (h1 : P 1)
    (hg : ∀ z, z % 3 = 2 → Bridge P z) :
    ∀ n, 0 < n → P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hbase : n = 1
    · simpa only [hbase] using h1
    by_cases he : n % 2 = 0
    · let m := n/2
      have hm : 0 < m := by dsimp [m]; omega
      have hmn : m < n := by dsimp [m]; omega
      have hnm : n = 2*m := by dsimp [m]; omega
      rw [hnm]
      exact (half_label hp m).mpr (ih m hmn hm)
    by_cases hq : n % 4 = 1
    · let t := n/4
      have hnt : n = 4*t+1 := by dsimp [t]; omega
      have hlt : 3*t+1 < n := by omega
      rw [hnt]
      exact (quarter_label hp t).mpr (ih _ hlt (by omega))
    · let m := n/2
      have hm : 0 < m := by dsimp [m]; omega
      have hmn : m < n := by dsimp [m]; omega
      have hodd : m % 2 = 1 := by dsimp [m]; omega
      have hnm : n = 2*m+1 := by dsimp [m]; omega
      rw [hnm]
      exact odd_mid_of_bridge hp hg m hodd (ih m hmn hm)

/-! ## Multiplication gates with exact prices -/

/-- Tripling at source 4t+1, price 12t+3. -/
def TriplingThrough (P : ℕ → Prop) (N : ℕ) : Prop :=
  ∀ t : ℕ, 12*t+3 ≤ N → P (4*t+1) → P (12*t+3)

/-- Ninefold multiplication at source 8t+5, price 12t+7.
The price, not the larger endpoint 72t+45, is the rank. -/
def NinefoldThrough (P : ℕ → Prop) (N : ℕ) : Prop :=
  ∀ t : ℕ, 12*t+7 ≤ N → P (8*t+5) → P (72*t+45)

theorem ninefold_price {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    P (12*t+7) ↔ P (72*t+45) := by
  have hl : P (12*t+7) ↔ P (27*t+17) := by
    calc
      P (12*t+7) ↔ P (18*t+11) := by
        apply step_label hp
        unfold collatzStep
        split_ifs <;> omega
      _ ↔ P (27*t+17) := by
        apply step_label hp
        unfold collatzStep
        split_ifs <;> omega
  have hr : P (72*t+45) ↔ P (27*t+17) := by
    calc
      P (72*t+45) ↔ P (108*t+68) := by
        apply step_label hp
        unfold collatzStep
        split_ifs <;> omega
      _ ↔ P (54*t+34) := by
        apply step_label hp
        unfold collatzStep
        split_ifs <;> omega
      _ ↔ P (27*t+17) := by
        apply step_label hp
        unfold collatzStep
        split_ifs <;> omega
  exact hl.trans hr.symm

/-- Finite price-bounded reduction; each induction source satisfies
4m <= 3n+1, so the augmented descent contracts uniformly. -/
theorem all_through_of_multiplication {P : ℕ → Prop} (hp : Invariant P)
    (h1 : P 1) (N : ℕ) (h3 : TriplingThrough P N) (h9 : NinefoldThrough P N) :
    ∀ n, 0 < n → n ≤ N → P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hN
    by_cases hbase : n = 1
    · simpa only [hbase] using h1
    by_cases he : n % 2 = 0
    · let m := n/2
      have hm : 0 < m := by dsimp [m]; omega
      have hmn : m < n := by dsimp [m]; omega
      have hnm : n = 2*m := by dsimp [m]; omega
      rw [hnm]
      exact (half_label hp m).mpr (ih m hmn hm (by omega))
    by_cases hq : n % 4 = 1
    · let t := n/4
      have hnt : n = 4*t+1 := by dsimp [t]; omega
      have hlt : 3*t+1 < n := by omega
      rw [hnt]
      exact (quarter_label hp t).mpr (ih _ hlt (by omega) (by omega))
    · let t := n/12
      have hc : n = 12*t+3 ∨ n = 12*t+7 ∨ n = 12*t+11 := by
        dsimp [t]
        omega
      rcases hc with h | h | h
      · have hs : 4*t+1 < n := by omega
        have src := ih _ hs (by omega) (by omega)
        rw [h] at hN ⊢
        exact h3 t hN src
      · have hs : 8*t+5 < n := by omega
        have src := ih _ hs (by omega) (by omega)
        rw [h] at hN ⊢
        exact (ninefold_price hp t).mpr (h9 t hN src)
      · have hs : 8*t+7 < n := by omega
        have src := ih _ hs (by omega) (by omega)
        have hs' : collatzStep (8*t+7) = n := by
          rw [h]
          unfold collatzStep
          split_ifs <;> omega
        exact (step_label hp hs').mp src

theorem reachesOne_invariant : Invariant reachesOne := by
  intro n
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      have h : n = 1 := by simpa using hk
      subst n
      exact ⟨1, by decide⟩
    | succ k =>
      exact ⟨k, by simpa only [Function.iterate_succ_apply] using hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k+1, by simpa only [Function.iterate_succ_apply] using hk⟩

private theorem one_reaches : reachesOne 1 := ⟨0, rfl⟩

theorem collatz_iff_one_sided_bridge :
    collatzConjecture ↔ ∀ z, z % 3 = 2 → Bridge reachesOne z := by
  constructor
  · intro hc z hz _
    exact hc _ (by omega)
  · intro hg
    exact all_of_bridge reachesOne_invariant one_reaches hg

/-- Exact bounded equivalence. The ninefold endpoint need not be <= N:
it carries the label of its price, which IS <= N. -/
theorem bounded_iff_multiplication (N : ℕ) :
    (∀ n, 0 < n → n ≤ N → reachesOne n) ↔
      TriplingThrough reachesOne N ∧ NinefoldThrough reachesOne N := by
  constructor
  · intro h
    constructor
    · intro t ht _
      exact h _ (by omega) ht
    · intro t ht _
      exact (ninefold_price reachesOne_invariant t).mp (h _ (by omega) ht)
  · rintro ⟨h3, h9⟩
    exact all_through_of_multiplication reachesOne_invariant one_reaches N h3 h9

theorem collatz_iff_multiplication :
    collatzConjecture ↔
      (∀ t : ℕ, reachesOne (4*t+1) → reachesOne (12*t+3)) ∧
      (∀ t : ℕ, reachesOne (8*t+5) → reachesOne (72*t+45)) := by
  constructor
  · intro hc
    exact ⟨fun t _ => hc _ (by omega), fun t _ => hc _ (by omega)⟩
  · rintro ⟨h3, h9⟩ n hn
    exact all_through_of_multiplication reachesOne_invariant one_reaches n
      (fun t _ => h3 t) (fun t _ => h9 t) n hn le_rfl

/-- The two research tracks connect in a single logical direction without
requiring a universal orbit-meeting claim or an external certificate. -/
theorem multiplication_of_bridge (hg : ∀ z, z % 3 = 2 → Bridge reachesOne z) :
    (∀ t : ℕ, reachesOne (4*t+1) → reachesOne (12*t+3)) ∧
    (∀ t : ℕ, reachesOne (8*t+5) → reachesOne (72*t+45)) :=
  collatz_iff_multiplication.mp (collatz_iff_one_sided_bridge.mpr hg)

end Collatz.DefectBridge

#print axioms Collatz.DefectBridge.mid_odd_transport
#print axioms Collatz.DefectBridge.mid_two
#print axioms Collatz.DefectBridge.mid_four
#print axioms Collatz.DefectBridge.odd_mid_of_bridge
#print axioms Collatz.DefectBridge.all_of_bridge
#print axioms Collatz.DefectBridge.ninefold_price
#print axioms Collatz.DefectBridge.all_through_of_multiplication
#print axioms Collatz.DefectBridge.reachesOne_invariant
#print axioms Collatz.DefectBridge.collatz_iff_one_sided_bridge
#print axioms Collatz.DefectBridge.bounded_iff_multiplication
#print axioms Collatz.DefectBridge.collatz_iff_multiplication
#print axioms Collatz.DefectBridge.multiplication_of_bridge
