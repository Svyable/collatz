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
      change (floor f n = floor f x) ↔ (floor f (f n) = floor f x)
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

/-- A uniform certificate that an arithmetic ray cannot contain a primitive
basin representative. The comparison point can lie on an inverse branch. -/
def EscapeRay (r M : ℕ) : Prop :=
  ∀ t : ℕ, ∃ m : ℕ, m < r + M*t ∧ Meet collatzStep (r + M*t) m

private theorem ray_step {n x y z : ℕ} (h : collatzStep x = y)
    (h' : collatzStep^[n] y = z) : collatzStep^[n+1] x = z := by
  rw [Function.iterate_succ_apply, h, h']

theorem escape_3_mod_16 : EscapeRay 3 16 := by
  intro t
  have hl : collatzStep^[4] (3 + 16 * t) = (2 + 9 * t) :=
    (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (3 + 16 * t) = (5 + 24 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (5 + 24 * t) = (8 + 36 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (8 + 36 * t) = (4 + 18 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (4 + 18 * t) = (2 + 9 * t)) rfl))))
  have hr : collatzStep^[0] (2 + 9 * t) = (2 + 9 * t) :=
    rfl
  exact ⟨2 + 9*t, by omega, 4, 0, hl.trans hr.symm⟩

theorem escape_11_mod_32 : EscapeRay 11 32 := by
  intro t
  have hl : collatzStep^[5] (11 + 32 * t) = (10 + 27 * t) :=
    (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (11 + 32 * t) = (17 + 48 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (17 + 48 * t) = (26 + 72 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (26 + 72 * t) = (13 + 36 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (13 + 36 * t) = (20 + 54 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (20 + 54 * t) = (10 + 27 * t)) rfl)))))
  have hr : collatzStep^[0] (10 + 27 * t) = (10 + 27 * t) :=
    rfl
  exact ⟨10 + 27*t, by omega, 5, 0, hl.trans hr.symm⟩

theorem escape_23_mod_32 : EscapeRay 23 32 := by
  intro t
  have hl : collatzStep^[5] (23 + 32 * t) = (20 + 27 * t) :=
    (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (23 + 32 * t) = (35 + 48 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (35 + 48 * t) = (53 + 72 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (53 + 72 * t) = (80 + 108 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (80 + 108 * t) = (40 + 54 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (40 + 54 * t) = (20 + 27 * t)) rfl)))))
  have hr : collatzStep^[0] (20 + 27 * t) = (20 + 27 * t) :=
    rfl
  exact ⟨20 + 27*t, by omega, 5, 0, hl.trans hr.symm⟩

theorem escape_15_mod_64 : EscapeRay 15 64 := by
  intro t
  have hl : collatzStep^[6] (15 + 64 * t) = (20 + 81 * t) :=
    (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (15 + 64 * t) = (23 + 96 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (23 + 96 * t) = (35 + 144 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (35 + 144 * t) = (53 + 216 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (53 + 216 * t) = (80 + 324 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (80 + 324 * t) = (40 + 162 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (40 + 162 * t) = (20 + 81 * t)) rfl))))))
  have hr : collatzStep^[1] (13 + 54 * t) = (20 + 81 * t) :=
    (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (13 + 54 * t) = (20 + 81 * t)) rfl)
  exact ⟨13 + 54*t, by omega, 6, 1, hl.trans hr.symm⟩

theorem escape_7_mod_128 : EscapeRay 7 128 := by
  intro t
  have hl : collatzStep^[7] (7 + 128 * t) = (5 + 81 * t) :=
    (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (7 + 128 * t) = (11 + 192 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (11 + 192 * t) = (17 + 288 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (17 + 288 * t) = (26 + 432 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (26 + 432 * t) = (13 + 216 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (13 + 216 * t) = (20 + 324 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (20 + 324 * t) = (10 + 162 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (10 + 162 * t) = (5 + 81 * t)) rfl)))))))
  have hr : collatzStep^[0] (5 + 81 * t) = (5 + 81 * t) :=
    rfl
  exact ⟨5 + 81*t, by omega, 7, 0, hl.trans hr.symm⟩

theorem escape_59_mod_128 : EscapeRay 59 128 := by
  intro t
  have hl : collatzStep^[7] (59 + 128 * t) = (38 + 81 * t) :=
    (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (59 + 128 * t) = (89 + 192 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (89 + 192 * t) = (134 + 288 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (134 + 288 * t) = (67 + 144 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (67 + 144 * t) = (101 + 216 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (101 + 216 * t) = (152 + 324 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (152 + 324 * t) = (76 + 162 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (76 + 162 * t) = (38 + 81 * t)) rfl)))))))
  have hr : collatzStep^[0] (38 + 81 * t) = (38 + 81 * t) :=
    rfl
  exact ⟨38 + 81*t, by omega, 7, 0, hl.trans hr.symm⟩

theorem escape_95_mod_128 : EscapeRay 95 128 := by
  intro t
  have hl : collatzStep^[7] (95 + 128 * t) = (182 + 243 * t) :=
    (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (95 + 128 * t) = (143 + 192 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (143 + 192 * t) = (215 + 288 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (215 + 288 * t) = (323 + 432 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (323 + 432 * t) = (485 + 648 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (485 + 648 * t) = (728 + 972 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (728 + 972 * t) = (364 + 486 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (364 + 486 * t) = (182 + 243 * t)) rfl)))))))
  have hr : collatzStep^[5] (71 + 96 * t) = (182 + 243 * t) :=
    (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (71 + 96 * t) = (107 + 144 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (107 + 144 * t) = (161 + 216 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (161 + 216 * t) = (242 + 324 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (242 + 324 * t) = (121 + 162 * t)) (ray_step (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (121 + 162 * t) = (182 + 243 * t)) rfl)))))
  exact ⟨71 + 96*t, by omega, 7, 5, hl.trans hr.symm⟩

theorem primitive_excludes_ray {r M n : ℕ} (h : Primitive n)
    (ray : EscapeRay r M) : n % M ≠ r := by
  intro hr
  have hn : n = r + M * (n / M) := by
    rw [← hr]
    exact (Nat.mod_add_div n M).symm
  obtain ⟨m, hm, he⟩ := ray (n / M)
  have hl := floor_le_of_meet he
  rw [← hn, h.2] at hl
  rw [← hn] at hm
  omega

/-- Exact frontier after seven symbolic escape rays, including two that
use a genuinely smaller inverse-branch start instead of forward descent. -/
def FrontierMask (n : ℕ) : Prop :=
  (n % 12 = 3 ∨ n % 12 = 7) ∧
  n % 16 ≠ 3 ∧ n % 32 ≠ 11 ∧ n % 32 ≠ 23 ∧
  n % 64 ≠ 15 ∧ n % 128 ≠ 7 ∧ n % 128 ≠ 59 ∧ n % 128 ≠ 95

theorem primitive_mask {n : ℕ} (h : Primitive n) : FrontierMask n :=
  ⟨primitive_residue h,
    primitive_excludes_ray h escape_3_mod_16,
    primitive_excludes_ray h escape_11_mod_32,
    primitive_excludes_ray h escape_23_mod_32,
    primitive_excludes_ray h escape_15_mod_64,
    primitive_excludes_ray h escape_7_mod_128,
    primitive_excludes_ray h escape_59_mod_128,
    primitive_excludes_ray h escape_95_mod_128⟩

def MaskedFrontier : Prop :=
  ∀ n : ℕ, 1 < n → FrontierMask n →
    ∃ m : ℕ, m < n ∧ Meet collatzStep n m

theorem collatz_iff_masked_frontier : collatzConjecture ↔ MaskedFrontier := by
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
    obtain ⟨m, hm, he⟩ := hf _ ht (primitive_mask hprim)
    have hl := floor_le_of_meet he
    rw [floor_idem] at hl
    omega

end Collatz.BasinFloor

#print axioms Collatz.BasinFloor.meet_trans
#print axioms Collatz.BasinFloor.floor_eq_iff_meet
#print axioms Collatz.BasinFloor.floor_eq_iff_all_labels
#print axioms Collatz.BasinFloor.floor_eq_one_iff_reaches
#print axioms Collatz.BasinFloor.primitive_residue
#print axioms Collatz.BasinFloor.collatz_iff_primitive_frontier
#print axioms Collatz.BasinFloor.profile_floor_iff_labels
#print axioms Collatz.BasinFloor.gate_free_floor
#print axioms Collatz.BasinFloor.escape_3_mod_16
#print axioms Collatz.BasinFloor.escape_11_mod_32
#print axioms Collatz.BasinFloor.escape_23_mod_32
#print axioms Collatz.BasinFloor.escape_15_mod_64
#print axioms Collatz.BasinFloor.escape_7_mod_128
#print axioms Collatz.BasinFloor.escape_59_mod_128
#print axioms Collatz.BasinFloor.escape_95_mod_128
#print axioms Collatz.BasinFloor.primitive_mask
#print axioms Collatz.BasinFloor.collatz_iff_masked_frontier
