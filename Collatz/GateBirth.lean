import Collatz.PaidConnectivity

/-! Gate-birth filtration: a common language for profile comparisons,
inverse bridges and other Collatz comparison families. All edges are
ordinary orbit edges or explicitly admitted, strictly budgeted gates.
The definitions do not assume that any open gate can be discharged. -/
namespace Collatz.GateBirth

open PaidConnectivity

structure Family (ι : Type) where
  left : ι → ℕ
  right : ι → ℕ
  admitted : ι → Prop
  rank : ι → ℕ

def EdgeAt {ι : Type} (F : Family ι) (N x y : ℕ) : Prop :=
  ∃ i, F.admitted i ∧ F.rank i < N ∧ x = F.left i ∧ y = F.right i

abbrev At {ι : Type} (F : Family ι) (N x y : ℕ) : Prop :=
  Reach collatzStep (EdgeAt F N) x y

theorem monotone {ι : Type} {F : Family ι} {N M x y : ℕ}
    (hNM : N ≤ M) (h : At F N x y) : At F M x y := by
  apply PaidConnectivity.mono _ h
  intro a b hab
  obtain ⟨i, ha, hr, hx, hy⟩ := hab
  exact ⟨i, ha, lt_of_lt_of_le hr hNM, hx, hy⟩

theorem compose_max {ι : Type} {F : Family ι} {N M x y z : ℕ}
    (h : At F N x y) (k : At F M y z) : At F (max N M) x z :=
  Reach.trans (monotone (le_max_left N M) h) (monotone (le_max_right N M) k)

def componentSetoid {ι : Type} (F : Family ι) (N : ℕ) : Setoid ℕ where
  r := At F N
  iseqv := ⟨fun x => Reach.refl x, fun h => Reach.symm h,
    fun h k => Reach.trans h k⟩

abbrev Component {ι : Type} (F : Family ι) (N : ℕ) :=
  Quotient (componentSetoid F N)

def component {ι : Type} (F : Family ι) (N x : ℕ) : Component F N :=
  Quotient.mk _ x

theorem component_eq_iff {ι : Type} (F : Family ι) (N x y : ℕ) :
    component F N x = component F N y ↔ At F N x y := by
  constructor
  · intro h
    exact Quotient.exact h
  · intro h
    exact Quotient.sound h

def transition {ι : Type} (F : Family ι) {N M : ℕ} (h : N ≤ M) :
    Component F N → Component F M :=
  Quotient.lift (fun x => component F M x)
    (fun _ _ hab => Quotient.sound (monotone h hab))

/-- Finite birth is the first budget at which two components coincide.
There need not be a finite birth for an arbitrary pair. -/
def Birth {ι : Type} (F : Family ι) (x y N : ℕ) : Prop :=
  At F N x y ∧ ∀ M, M < N → ¬ At F M x y

theorem birth_exists {ι : Type} {F : Family ι} {x y N : ℕ}
    (h : At F N x y) : ∃ M, Birth F x y M := by
  classical
  have ex : ∃ n, At F n x y := ⟨N, h⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  intro m hm ht
  have hl := Nat.find_min' ex ht
  omega

theorem birth_le_iff {ι : Type} {F : Family ι} {x y N M : ℕ}
    (h : Birth F x y N) : At F M x y ↔ N ≤ M := by
  constructor
  · intro hm
    by_contra hn
    exact h.2 M (by omega) hm
  · intro hm
    exact monotone hm h.1

/-- A critical gate is born only when edges at its own rank are allowed.
This is a rank obstruction, not a nonterminating integer. -/
def Critical {ι : Type} (F : Family ι) (i : ι) : Prop :=
  Birth F (F.left i) (F.right i) (F.rank i + 1)

theorem critical_iff_unpaid {ι : Type} (F : Family ι) (i : ι)
    (ha : F.admitted i) :
    Critical F i ↔ ¬ At F (F.rank i) (F.left i) (F.right i) := by
  constructor
  · intro h ht
    exact h.2 (F.rank i) (by omega) ht
  · intro h
    refine ⟨Reach.gate ⟨i, ha, by omega, rfl, rfl⟩, ?_⟩
    intro m hm ht
    exact h (monotone (by omega) ht)

theorem critical_iff_split {ι : Type} (F : Family ι) (i : ι)
    (ha : F.admitted i) :
    Critical F i ↔
      component F (F.rank i) (F.left i) ≠ component F (F.rank i) (F.right i) := by
  rw [critical_iff_unpaid F i ha]
  exact not_congr (component_eq_iff F _ _ _).symm

/-- No positive-rank gate is needed when every admitted comparison has a
strictly lower-budget proof. Well-founded rank induction removes all
assumed gates, even when proofs alternate between different families. -/
theorem eliminate_rank {ι : Type} (F : Family ι)
    (h : ∀ i, F.admitted i → At F (F.rank i) (F.left i) (F.right i)) :
    ∀ i, F.admitted i → At F 0 (F.left i) (F.right i) := by
  intro i ha
  apply PaidConnectivity.complete
  intro P hp _
  have aux : ∀ n : ℕ, ∀ j, F.rank j = n → F.admitted j →
      (P (F.left j) ↔ P (F.right j)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro j hj hja
      apply PaidConnectivity.sound hp _ (h j hja)
      intro x y hxy
      obtain ⟨k, hk, hr, rfl, rfl⟩ := hxy
      exact ih (F.rank k) (by omega) k rfl hk
  exact aux (F.rank i) i rfl ha

def Meet (x y : ℕ) : Prop :=
  ∃ a b : ℕ, collatzStep^[a] x = collatzStep^[b] y

private theorem meet_trans {x y z : ℕ} (h : Meet x y) (k : Meet y z) :
    Meet x z := by
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨c, d, hcd⟩ := k
  refine ⟨c+a, b+d, ?_⟩
  calc
    collatzStep^[c+a] x = collatzStep^[c] (collatzStep^[a] x) := by
      rw [Function.iterate_add_apply]
    _ = collatzStep^[c] (collatzStep^[b] y) := by rw [hab]
    _ = collatzStep^[c+b] y := by rw [Function.iterate_add_apply]
    _ = collatzStep^[b+c] y := by rw [Nat.add_comm c b]
    _ = collatzStep^[b] (collatzStep^[c] y) := by rw [Function.iterate_add_apply]
    _ = collatzStep^[b] (collatzStep^[d] z) := by rw [hcd]
    _ = collatzStep^[b+d] z := by rw [Function.iterate_add_apply]

theorem zero_iff_meet {ι : Type} (F : Family ι) (x y : ℕ) :
    At F 0 x y ↔ Meet x y := by
  constructor
  · intro h
    induction h with
    | refl x => exact ⟨0, 0, rfl⟩
    | orbit x => exact ⟨1, 0, by simp⟩
    | gate h =>
      obtain ⟨i, _, hr, _, _⟩ := h
      omega
    | symm h ih =>
      obtain ⟨a, b, hab⟩ := ih
      exact ⟨b, a, hab.symm⟩
    | trans h k ih₁ ih₂ => exact meet_trans ih₁ ih₂
  · rintro ⟨a, b, hab⟩
    have path : ∀ n x, At F 0 x (collatzStep^[n] x) := by
      intro n
      induction n with
      | zero => intro x; exact Reach.refl x
      | succ n ih =>
        intro x
        rw [Function.iterate_succ_apply]
        exact Reach.trans (Reach.orbit x) (ih (collatzStep x))
    exact Reach.trans (path a x) (by rw [hab]; exact Reach.symm (path b y))

theorem all_descend_iff_meet {ι : Type} (F : Family ι) :
    (∀ i, F.admitted i → At F (F.rank i) (F.left i) (F.right i)) ↔
    (∀ i, F.admitted i → Meet (F.left i) (F.right i)) := by
  constructor
  · intro h i hi
    exact (zero_iff_meet F _ _).mp (eliminate_rank F h i hi)
  · intro h i hi
    exact monotone (Nat.zero_le _) ((zero_iff_meet F _ _).mpr (h i hi))

/-- The disjoint sum permits genuine cross-family proof exchange. A common
natural-valued rank is an explicit input, not supplied by the construction. -/
def joint {ι κ : Type} (F : Family ι) (G : Family κ) : Family (ι ⊕ κ) where
  left := Sum.elim F.left G.left
  right := Sum.elim F.right G.right
  admitted := Sum.elim F.admitted G.admitted
  rank := Sum.elim F.rank G.rank

def principia (admitted : ℕ → Prop) (rank : ℕ → ℕ) : Family ℕ where
  left := id
  right := fun B => 9*B-1
  admitted := fun B => 0 < B ∧ admitted B
  rank := rank

def inverseBridge (rank : ℕ → ℕ) : Family ℕ where
  left := id
  right := fun z => 6*z+1
  admitted := fun z => 0 < z ∧ z % 3 = 2
  rank := rank

theorem principia_iff_labels (admitted : ℕ → Prop) (rank : ℕ → ℕ) (B : ℕ) :
    At (principia admitted rank) (rank B) B (9*B-1) ↔
    (∀ P : ℕ → Prop, (∀ z, P z ↔ P (collatzStep z)) →
      (∀ c, 0 < c → admitted c → rank c < rank B → (P c ↔ P (9*c-1))) →
      (P B ↔ P (9*B-1))) := by
  have h : At (principia admitted rank) (rank B) B (9*B-1) ↔
      Reach collatzStep (Paid admitted rank B) B (9*B-1) := by
    constructor
    · intro ht
      apply PaidConnectivity.mono _ ht
      intro x y he
      change ∃ c, (0 < c ∧ admitted c) ∧ rank c < rank B ∧ x = c ∧ y = 9*c-1 at he
      obtain ⟨c, ⟨hc, ha⟩, hr, hx, hy⟩ := he
      subst x
      exact ⟨hc, ha, hr, hy⟩
    · intro ht
      apply PaidConnectivity.mono _ ht
      intro x y he
      obtain ⟨hc, ha, hr, hy⟩ := he
      exact ⟨x, ⟨hc, ha⟩, hr, rfl, hy⟩
  exact h.trans (PaidConnectivity.iff_rank_comparison admitted rank B)

theorem joint_exchange {ι κ : Type} (F : Family ι) (G : Family κ)
    (hF : ∀ i, F.admitted i → At (joint F G) (F.rank i) (F.left i) (F.right i))
    (hG : ∀ j, G.admitted j → At (joint F G) (G.rank j) (G.left j) (G.right j)) :
    (∀ i, F.admitted i → Meet (F.left i) (F.right i)) ∧
    (∀ j, G.admitted j → Meet (G.left j) (G.right j)) := by
  have h : ∀ k, (joint F G).admitted k →
      At (joint F G) ((joint F G).rank k) ((joint F G).left k) ((joint F G).right k) := by
    intro k
    cases k with
    | inl i => exact hF i
    | inr j => exact hG j
  have hm := (all_descend_iff_meet (joint F G)).mp h
  exact ⟨fun i hi => hm (Sum.inl i) hi, fun j hj => hm (Sum.inr j) hj⟩

#print axioms compose_max
#print axioms component_eq_iff
#print axioms birth_exists
#print axioms birth_le_iff
#print axioms critical_iff_unpaid
#print axioms critical_iff_split
#print axioms eliminate_rank
#print axioms zero_iff_meet
#print axioms all_descend_iff_meet
#print axioms principia_iff_labels
#print axioms joint_exchange

end Collatz.GateBirth
