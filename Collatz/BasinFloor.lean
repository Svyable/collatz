import Collatz.PrincipiaGateFree

/-! Canonical minimum of an asynchronous orbit component.
This is a noncomputable invariant, not a termination algorithm.
The exact frontier below is a conjecture equivalent to the engine target
if the proposed reductions pass the kernel and axiom checks. -/
namespace Collatz.BasinFloor

def Meet (f : ℕ → ℕ) (x y : ℕ) : Prop :=
  ∃ i j : ℕ, f^[i] x = f^[j] y

theorem meet_refl (f : ℕ → ℕ) (x : ℕ) : Meet f x x :=
  ⟨0, 0, rfl⟩

theorem meet_symm {f : ℕ → ℕ} {x y : ℕ} (h : Meet f x y) : Meet f y x := by
  obtain ⟨i, j, h⟩ := h
  exact ⟨j, i, h.symm⟩

theorem meet_trans {f : ℕ → ℕ} {x y z : ℕ}
    (h : Meet f x y) (h' : Meet f y z) : Meet f x z := by
  obtain ⟨i, j, hij⟩ := h
  obtain ⟨k, l, hkl⟩ := h'
  refine ⟨k + i, j + l, ?_⟩
  calc
    f^[k + i] x = f^[k] (f^[i] x) := by rw [Function.iterate_add_apply]
    _ = f^[k] (f^[j] y) := by rw [hij]
    _ = f^[k + j] y := by rw [Function.iterate_add_apply]
    _ = f^[j + k] y := by rw [Nat.add_comm k j]
    _ = f^[j] (f^[k] y) := by rw [Function.iterate_add_apply]
    _ = f^[j] (f^[l] z) := by rw [hkl]
    _ = f^[j + l] z := by rw [Function.iterate_add_apply]

theorem meet_step (f : ℕ → ℕ) (x : ℕ) : Meet f x (f x) :=
  ⟨1, 0, by simp⟩

def Invariant (f : ℕ → ℕ) (P : ℕ → Prop) : Prop :=
  ∀ n, P n ↔ P (f n)

theorem iter_label {f : ℕ → ℕ} {P : ℕ → Prop} (hp : Invariant f P)
    (t x : ℕ) : P x ↔ P (f^[t] x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact (hp x).trans (ih (f x))

theorem meet_label {f : ℕ → ℕ} {P : ℕ → Prop} (hp : Invariant f P)
    {x y : ℕ} (h : Meet f x y) : P x ↔ P y := by
  obtain ⟨i, j, h⟩ := h
  calc
    P x ↔ P (f^[i] x) := iter_label hp i x
    _ ↔ P (f^[j] y) := by rw [h]
    _ ↔ P y := (iter_label hp j y).symm

private theorem exists_meet (f : ℕ → ℕ) (x : ℕ) : ∃ y, Meet f x y :=
  ⟨x, meet_refl f x⟩

noncomputable def floor (f : ℕ → ℕ) (x : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_meet f x)

theorem floor_meet (f : ℕ → ℕ) (x : ℕ) : Meet f x (floor f x) := by
  classical
  unfold floor
  exact Nat.find_spec (exists_meet f x)

theorem floor_le_of_meet {f : ℕ → ℕ} {x y : ℕ} (h : Meet f x y) :
    floor f x ≤ y := by
  classical
  unfold floor
  exact Nat.find_min' (exists_meet f x) h

theorem floor_le (f : ℕ → ℕ) (x : ℕ) : floor f x ≤ x :=
  floor_le_of_meet (meet_refl f x)

theorem floor_eq_iff_meet (f : ℕ → ℕ) (x y : ℕ) :
    floor f x = floor f y ↔ Meet f x y := by
  constructor
  · intro h
    have hy := floor_meet f y
    rw [← h] at hy
    exact meet_trans (floor_meet f x) (meet_symm hy)
  · intro h
    exact le_antisymm
      (floor_le_of_meet (meet_trans h (floor_meet f y)))
      (floor_le_of_meet (meet_trans (meet_symm h) (floor_meet f x)))

theorem floor_step (f : ℕ → ℕ) (x : ℕ) :
    floor f x = floor f (f x) :=
  (floor_eq_iff_meet f x (f x)).mpr (meet_step f x)

theorem floor_idem (f : ℕ → ℕ) (x : ℕ) :
    floor f (floor f x) = floor f x :=
  ((floor_eq_iff_meet f x (floor f x)).mpr (floor_meet f x)).symm

/-- One scalar equality represents every orbit-invariant Boolean comparison. -/
theorem floor_eq_iff_all_labels (f : ℕ → ℕ) (x y : ℕ) :
    floor f x = floor f y ↔ ∀ P : ℕ → Prop, Invariant f P → (P x ↔ P y) := by
  constructor
  · intro h P hp
    exact meet_label hp ((floor_eq_iff_meet f x y).mp h)
  · intro h
    have hp : Invariant f (fun n => floor f n = floor f x) := by
      intro n
      rw [← floor_step f n]
    exact ((h _ hp).mp rfl).symm

theorem positive_invariant : Invariant collatzStep (fun n => 0 < n) := by
  intro n
  unfold collatzStep
  split_ifs <;> omega

theorem floor_pos {n : ℕ} (hn : 0 < n) : 0 < floor collatzStep n :=
  (meet_label positive_invariant (floor_meet collatzStep n)).mp hn

theorem floor_one : floor collatzStep 1 = 1 := by
  have h := floor_pos (n := 1) (by decide)
  have h' := floor_le collatzStep 1
  omega

theorem reaches_invariant : Invariant collatzStep reachesOne := by
  intro x
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero =>
      change x = 1 at hn
      subst x
      exact ⟨1, by decide⟩
    | succ n =>
      exact ⟨n, by simpa only [Function.iterate_succ_apply] using hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, by rwa [Function.iterate_succ_apply]⟩

theorem floor_eq_one_iff_reaches (n : ℕ) :
    floor collatzStep n = 1 ↔ reachesOne n := by
  constructor
  · intro h
    have hm : Meet collatzStep n 1 := by simpa only [h] using floor_meet collatzStep n
    exact (meet_label reaches_invariant hm).mpr ⟨0, rfl⟩
  · rintro ⟨i, hi⟩
    have hm : Meet collatzStep n 1 := ⟨i, 0, by simpa using hi⟩
    exact ((floor_eq_iff_meet collatzStep n 1).mpr hm).trans floor_one

def Primitive (n : ℕ) : Prop := 1 < n ∧ floor collatzStep n = n

/-- A primitive component cannot have an even representative, a one-mod-four
representative, or a smaller odd inverse at two mod three. -/
theorem primitive_residue {n : ℕ} (h : Primitive n) :
    n % 12 = 3 ∨ n % 12 = 7 := by
  obtain ⟨hn, hf⟩ := h
  have lower : ∀ m, Meet collatzStep n m → n ≤ m := by
    intro m hm
    have hh := floor_le_of_meet hm
    rwa [hf] at hh
  have odd : n % 2 = 1 := by
    by_contra hh
    have he : n % 2 = 0 := by omega
    have hs : collatzStep n = n / 2 := by simp [collatzStep, he]
    have hm := lower (collatzStep n) (meet_step collatzStep n)
    omega
  have notfour : n % 4 ≠ 1 := by
    intro h4
    have h1 : collatzStep n = (3*n+1)/2 := by
      unfold collatzStep
      split_ifs <;> omega
    have h2 : collatzStep (collatzStep n) = (3*n+1)/4 := by
      rw [h1]
      unfold collatzStep
      split_ifs <;> omega
    have hm := lower (collatzStep (collatzStep n))
      (meet_trans (meet_step collatzStep n) (meet_step collatzStep (collatzStep n)))
    omega
  have notthree : n % 3 ≠ 2 := by
    intro h3
    let m := (2*n-1)/3
    have hs : collatzStep m = n := by
      dsimp [m]
      unfold collatzStep
      split_ifs <;> omega
    have hm : Meet collatzStep n m := by
      have he := meet_step collatzStep m
      rw [hs] at he
      exact meet_symm he
    have hle := lower m hm
    dsimp [m] at hle
    omega
  omega

/-- Exact unresolved frontier: find any smaller component representative.
The clocks need not agree or be uniformly bounded. -/
def PrimitiveFrontier : Prop :=
  ∀ n : ℕ, 1 < n → (n % 12 = 3 ∨ n % 12 = 7) →
    ∃ m : ℕ, m < n ∧ Meet collatzStep n m

theorem collatz_iff_primitive_frontier : collatzConjecture ↔ PrimitiveFrontier := by
  constructor
  · intro hc n hn _
    obtain ⟨i, hi⟩ := hc n (by omega)
    exact ⟨1, hn, i, 0, by simpa using hi⟩
  · intro hf n hn
    apply (floor_eq_one_iff_reaches n).mp
    have hp := floor_pos hn
    by_contra hne
    have ht : 1 < floor collatzStep n := by omega
    have hprim : Primitive (floor collatzStep n) :=
      ⟨ht, floor_idem collatzStep n⟩
    obtain ⟨m, hm, hmeet⟩ := hf _ ht (primitive_residue hprim)
    have hl := floor_le_of_meet hmeet
    rw [floor_idem] at hl
    omega

/-- Arithmetic form of the profile: all invariant labels agree exactly when
the two canonical basin floors agree. -/
def ProfileFloor (k : ℕ) : Prop :=
  floor collatzStep (10 + 144*k) = floor collatzStep (89 + 1296*k)

theorem profile_floor_iff_labels (k : ℕ) :
    ProfileFloor k ↔ ∀ P : ℕ → Prop, Invariant collatzStep P →
      (P (10 + 144*k) ↔ P (89 + 1296*k)) :=
  floor_eq_iff_all_labels collatzStep _ _

/-- Import the already checked gate-free affine certificates without any
sparse rank payment or assumption on the basin floor. -/
theorem gate_free_floor (j : ℕ) (h : Collatz.PrincipiaGateFree.Covered j) :
    ProfileFloor (22 + 32*j) := by
  apply (profile_floor_iff_labels _).mpr
  intro P hp
  exact Collatz.PrincipiaGateFree.profile_of_covered hp j h

end Collatz.BasinFloor

#print axioms Collatz.BasinFloor.meet_trans
#print axioms Collatz.BasinFloor.floor_eq_iff_meet
#print axioms Collatz.BasinFloor.floor_eq_iff_all_labels
#print axioms Collatz.BasinFloor.floor_eq_one_iff_reaches
#print axioms Collatz.BasinFloor.primitive_residue
#print axioms Collatz.BasinFloor.collatz_iff_primitive_frontier
#print axioms Collatz.BasinFloor.profile_floor_iff_labels
#print axioms Collatz.BasinFloor.gate_free_floor
