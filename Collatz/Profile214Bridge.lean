import Collatz.Engine

/-!
# Profile 214: orbit coalescence certificates
Independent affine replay in the canonical shortcut engine. Source of the
target and adjacent normalization: PrincipiaMathOrg/collatz-low-clocks
commit 11eed2df36508618af4ec2a3df933af752e8d6d2, OneFamilyNormalForm
and OneFamilyStepBridge. No external result is assumed in this module.
Search bounds are not convergence claims. No claim of new coverage of Residual11.
-/
namespace Collatz.Profile214Bridge

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def Invariant (P : ℕ → Prop) : Prop := ∀ n, P n ↔ P (collatzStep n)
def Profile (P : ℕ → Prop) (k : ℕ) : Prop :=
  P (10 + 144 * k) ↔ P (89 + 1296 * k)
def Adjacent (P : ℕ → Prop) (j : ℕ) : Prop :=
  P (4525 + 6561 * j) ↔ P (4526 + 6561 * j)

private theorem stepEq {x y : ℕ}
    (h : (x % 2 = 0 ∧ 2 * y = x) ∨ (x % 2 = 1 ∧ 2 * y = 3 * x + 1)) :
    collatzStep x = y := by
  unfold collatzStep
  split_ifs <;> omega

private theorem iterStep {n x y z : ℕ} (h : collatzStep x = y)
    (h' : collatzStep^[n] y = z) : collatzStep^[n + 1] x = z := by
  rw [Function.iterate_succ_apply, h, h']

private theorem iterLabel {P : ℕ → Prop} (hp : Invariant P)
    {n x y : ℕ} (h : collatzStep^[n] x = y) : P x ↔ P y := by
  subst y
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact (hp x).trans (ih (collatzStep x))

private theorem meetLabel {P : ℕ → Prop} (hp : Invariant P)
    {m n x y z : ℕ} (hx : collatzStep^[m] x = z)
    (hy : collatzStep^[n] y = z) : P x ↔ P y :=
  (iterLabel hp hx).trans (iterLabel hp hy).symm

theorem reachesOne_invariant : Invariant reachesOne := by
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

theorem adjacent_3_7 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Adjacent P (7 + 8 * t) := by
  have hl : collatzStep^[3] (50452 + 52488 * t) = (18920 + 19683 * t) :=
    (iterStep (stepEq (y := (25226 + 26244 * t)) (by omega))
    (iterStep (stepEq (y := (12613 + 13122 * t)) (by omega))
    (iterStep (stepEq (y := (18920 + 19683 * t)) (by omega))
    (rfl))))
  have hr : collatzStep^[3] (50453 + 52488 * t) = (18920 + 19683 * t) :=
    (iterStep (stepEq (y := (75680 + 78732 * t)) (by omega))
    (iterStep (stepEq (y := (37840 + 39366 * t)) (by omega))
    (iterStep (stepEq (y := (18920 + 19683 * t)) (by omega))
    (rfl))))
  unfold Adjacent
  rw [show 4525 + 6561 * (7 + 8 * t) = (50452 + 52488 * t) by omega,
      show 4526 + 6561 * (7 + 8 * t) = (50453 + 52488 * t) by omega]
  exact meetLabel hp hl hr

theorem adjacent_4_5 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Adjacent P (5 + 16 * t) := by
  have hl : collatzStep^[4] (37330 + 104976 * t) = (20999 + 59049 * t) :=
    (iterStep (stepEq (y := (18665 + 52488 * t)) (by omega))
    (iterStep (stepEq (y := (27998 + 78732 * t)) (by omega))
    (iterStep (stepEq (y := (13999 + 39366 * t)) (by omega))
    (iterStep (stepEq (y := (20999 + 59049 * t)) (by omega))
    (rfl)))))
  have hr : collatzStep^[4] (37331 + 104976 * t) = (20999 + 59049 * t) :=
    (iterStep (stepEq (y := (55997 + 157464 * t)) (by omega))
    (iterStep (stepEq (y := (83996 + 236196 * t)) (by omega))
    (iterStep (stepEq (y := (41998 + 118098 * t)) (by omega))
    (iterStep (stepEq (y := (20999 + 59049 * t)) (by omega))
    (rfl)))))
  unfold Adjacent
  rw [show 4525 + 6561 * (5 + 16 * t) = (37330 + 104976 * t) by omega,
      show 4526 + 6561 * (5 + 16 * t) = (37331 + 104976 * t) by omega]
  exact meetLabel hp hl hr

theorem adjacent_5_9 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Adjacent P (9 + 32 * t) := by
  have hl : collatzStep^[5] (63574 + 209952 * t) = (53642 + 177147 * t) :=
    (iterStep (stepEq (y := (31787 + 104976 * t)) (by omega))
    (iterStep (stepEq (y := (47681 + 157464 * t)) (by omega))
    (iterStep (stepEq (y := (71522 + 236196 * t)) (by omega))
    (iterStep (stepEq (y := (35761 + 118098 * t)) (by omega))
    (iterStep (stepEq (y := (53642 + 177147 * t)) (by omega))
    (rfl))))))
  have hr : collatzStep^[5] (63575 + 209952 * t) = (53642 + 177147 * t) :=
    (iterStep (stepEq (y := (95363 + 314928 * t)) (by omega))
    (iterStep (stepEq (y := (143045 + 472392 * t)) (by omega))
    (iterStep (stepEq (y := (214568 + 708588 * t)) (by omega))
    (iterStep (stepEq (y := (107284 + 354294 * t)) (by omega))
    (iterStep (stepEq (y := (53642 + 177147 * t)) (by omega))
    (rfl))))))
  unfold Adjacent
  rw [show 4525 + 6561 * (9 + 32 * t) = (63574 + 209952 * t) by omega,
      show 4526 + 6561 * (9 + 32 * t) = (63575 + 209952 * t) by omega]
  exact meetLabel hp hl hr

theorem adjacent_5_24 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Adjacent P (24 + 32 * t) := by
  have hl : collatzStep^[5] (161989 + 209952 * t) = (45560 + 59049 * t) :=
    (iterStep (stepEq (y := (242984 + 314928 * t)) (by omega))
    (iterStep (stepEq (y := (121492 + 157464 * t)) (by omega))
    (iterStep (stepEq (y := (60746 + 78732 * t)) (by omega))
    (iterStep (stepEq (y := (30373 + 39366 * t)) (by omega))
    (iterStep (stepEq (y := (45560 + 59049 * t)) (by omega))
    (rfl))))))
  have hr : collatzStep^[5] (161990 + 209952 * t) = (45560 + 59049 * t) :=
    (iterStep (stepEq (y := (80995 + 104976 * t)) (by omega))
    (iterStep (stepEq (y := (121493 + 157464 * t)) (by omega))
    (iterStep (stepEq (y := (182240 + 236196 * t)) (by omega))
    (iterStep (stepEq (y := (91120 + 118098 * t)) (by omega))
    (iterStep (stepEq (y := (45560 + 59049 * t)) (by omega))
    (rfl))))))
  unfold Adjacent
  rw [show 4525 + 6561 * (24 + 32 * t) = (161989 + 209952 * t) by omega,
      show 4526 + 6561 * (24 + 32 * t) = (161990 + 209952 * t) by omega]
  exact meetLabel hp hl hr

theorem adjacent_6_0 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Adjacent P (0 + 64 * t) := by
  have hl : collatzStep^[6] (4525 + 419904 * t) = (1910 + 177147 * t) :=
    (iterStep (stepEq (y := (6788 + 629856 * t)) (by omega))
    (iterStep (stepEq (y := (3394 + 314928 * t)) (by omega))
    (iterStep (stepEq (y := (1697 + 157464 * t)) (by omega))
    (iterStep (stepEq (y := (2546 + 236196 * t)) (by omega))
    (iterStep (stepEq (y := (1273 + 118098 * t)) (by omega))
    (iterStep (stepEq (y := (1910 + 177147 * t)) (by omega))
    (rfl)))))))
  have hr : collatzStep^[6] (4526 + 419904 * t) = (1910 + 177147 * t) :=
    (iterStep (stepEq (y := (2263 + 209952 * t)) (by omega))
    (iterStep (stepEq (y := (3395 + 314928 * t)) (by omega))
    (iterStep (stepEq (y := (5093 + 472392 * t)) (by omega))
    (iterStep (stepEq (y := (7640 + 708588 * t)) (by omega))
    (iterStep (stepEq (y := (3820 + 354294 * t)) (by omega))
    (iterStep (stepEq (y := (1910 + 177147 * t)) (by omega))
    (rfl)))))))
  unfold Adjacent
  rw [show 4525 + 6561 * (0 + 64 * t) = (4525 + 419904 * t) by omega,
      show 4526 + 6561 * (0 + 64 * t) = (4526 + 419904 * t) by omega]
  exact meetLabel hp hl hr

theorem adjacent_6_1 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Adjacent P (1 + 64 * t) := by
  have hl : collatzStep^[6] (11086 + 419904 * t) = (14033 + 531441 * t) :=
    (iterStep (stepEq (y := (5543 + 209952 * t)) (by omega))
    (iterStep (stepEq (y := (8315 + 314928 * t)) (by omega))
    (iterStep (stepEq (y := (12473 + 472392 * t)) (by omega))
    (iterStep (stepEq (y := (18710 + 708588 * t)) (by omega))
    (iterStep (stepEq (y := (9355 + 354294 * t)) (by omega))
    (iterStep (stepEq (y := (14033 + 531441 * t)) (by omega))
    (rfl)))))))
  have hr : collatzStep^[6] (11087 + 419904 * t) = (14033 + 531441 * t) :=
    (iterStep (stepEq (y := (16631 + 629856 * t)) (by omega))
    (iterStep (stepEq (y := (24947 + 944784 * t)) (by omega))
    (iterStep (stepEq (y := (37421 + 1417176 * t)) (by omega))
    (iterStep (stepEq (y := (56132 + 2125764 * t)) (by omega))
    (iterStep (stepEq (y := (28066 + 1062882 * t)) (by omega))
    (iterStep (stepEq (y := (14033 + 531441 * t)) (by omega))
    (rfl)))))))
  unfold Adjacent
  rw [show 4525 + 6561 * (1 + 64 * t) = (11086 + 419904 * t) by omega,
      show 4526 + 6561 * (1 + 64 * t) = (11087 + 419904 * t) by omega]
  exact meetLabel hp hl hr

theorem adjacent_7_4 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Adjacent P (4 + 128 * t) := by
  have hl : collatzStep^[7] (30769 + 839808 * t) = (6491 + 177147 * t) :=
    (iterStep (stepEq (y := (46154 + 1259712 * t)) (by omega))
    (iterStep (stepEq (y := (23077 + 629856 * t)) (by omega))
    (iterStep (stepEq (y := (34616 + 944784 * t)) (by omega))
    (iterStep (stepEq (y := (17308 + 472392 * t)) (by omega))
    (iterStep (stepEq (y := (8654 + 236196 * t)) (by omega))
    (iterStep (stepEq (y := (4327 + 118098 * t)) (by omega))
    (iterStep (stepEq (y := (6491 + 177147 * t)) (by omega))
    (rfl))))))))
  have hr : collatzStep^[7] (30770 + 839808 * t) = (6491 + 177147 * t) :=
    (iterStep (stepEq (y := (15385 + 419904 * t)) (by omega))
    (iterStep (stepEq (y := (23078 + 629856 * t)) (by omega))
    (iterStep (stepEq (y := (11539 + 314928 * t)) (by omega))
    (iterStep (stepEq (y := (17309 + 472392 * t)) (by omega))
    (iterStep (stepEq (y := (25964 + 708588 * t)) (by omega))
    (iterStep (stepEq (y := (12982 + 354294 * t)) (by omega))
    (iterStep (stepEq (y := (6491 + 177147 * t)) (by omega))
    (rfl))))))))
  unfold Adjacent
  rw [show 4525 + 6561 * (4 + 128 * t) = (30769 + 839808 * t) by omega,
      show 4526 + 6561 * (4 + 128 * t) = (30770 + 839808 * t) by omega]
  exact meetLabel hp hl hr

theorem adjacent_7_17 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Adjacent P (17 + 128 * t) := by
  have hl : collatzStep^[7] (116062 + 839808 * t) = (220340 + 1594323 * t) :=
    (iterStep (stepEq (y := (58031 + 419904 * t)) (by omega))
    (iterStep (stepEq (y := (87047 + 629856 * t)) (by omega))
    (iterStep (stepEq (y := (130571 + 944784 * t)) (by omega))
    (iterStep (stepEq (y := (195857 + 1417176 * t)) (by omega))
    (iterStep (stepEq (y := (293786 + 2125764 * t)) (by omega))
    (iterStep (stepEq (y := (146893 + 1062882 * t)) (by omega))
    (iterStep (stepEq (y := (220340 + 1594323 * t)) (by omega))
    (rfl))))))))
  have hr : collatzStep^[7] (116063 + 839808 * t) = (220340 + 1594323 * t) :=
    (iterStep (stepEq (y := (174095 + 1259712 * t)) (by omega))
    (iterStep (stepEq (y := (261143 + 1889568 * t)) (by omega))
    (iterStep (stepEq (y := (391715 + 2834352 * t)) (by omega))
    (iterStep (stepEq (y := (587573 + 4251528 * t)) (by omega))
    (iterStep (stepEq (y := (881360 + 6377292 * t)) (by omega))
    (iterStep (stepEq (y := (440680 + 3188646 * t)) (by omega))
    (iterStep (stepEq (y := (220340 + 1594323 * t)) (by omega))
    (rfl))))))))
  unfold Adjacent
  rw [show 4525 + 6561 * (17 + 128 * t) = (116062 + 839808 * t) by omega,
      show 4526 + 6561 * (17 + 128 * t) = (116063 + 839808 * t) by omega]
  exact meetLabel hp hl hr

theorem adjacent_7_112 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Adjacent P (112 + 128 * t) := by
  have hl : collatzStep^[7] (739357 + 839808 * t) = (467876 + 531441 * t) :=
    (iterStep (stepEq (y := (1109036 + 1259712 * t)) (by omega))
    (iterStep (stepEq (y := (554518 + 629856 * t)) (by omega))
    (iterStep (stepEq (y := (277259 + 314928 * t)) (by omega))
    (iterStep (stepEq (y := (415889 + 472392 * t)) (by omega))
    (iterStep (stepEq (y := (623834 + 708588 * t)) (by omega))
    (iterStep (stepEq (y := (311917 + 354294 * t)) (by omega))
    (iterStep (stepEq (y := (467876 + 531441 * t)) (by omega))
    (rfl))))))))
  have hr : collatzStep^[7] (739358 + 839808 * t) = (467876 + 531441 * t) :=
    (iterStep (stepEq (y := (369679 + 419904 * t)) (by omega))
    (iterStep (stepEq (y := (554519 + 629856 * t)) (by omega))
    (iterStep (stepEq (y := (831779 + 944784 * t)) (by omega))
    (iterStep (stepEq (y := (1247669 + 1417176 * t)) (by omega))
    (iterStep (stepEq (y := (1871504 + 2125764 * t)) (by omega))
    (iterStep (stepEq (y := (935752 + 1062882 * t)) (by omega))
    (iterStep (stepEq (y := (467876 + 531441 * t)) (by omega))
    (rfl))))))))
  unfold Adjacent
  rw [show 4525 + 6561 * (112 + 128 * t) = (739357 + 839808 * t) by omega,
      show 4526 + 6561 * (112 + 128 * t) = (739358 + 839808 * t) by omega]
  exact meetLabel hp hl hr

theorem adjacent_8_16 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Adjacent P (16 + 256 * t) := by
  have hl : collatzStep^[8] (109501 + 1679616 * t) = (103943 + 1594323 * t) :=
    (iterStep (stepEq (y := (164252 + 2519424 * t)) (by omega))
    (iterStep (stepEq (y := (82126 + 1259712 * t)) (by omega))
    (iterStep (stepEq (y := (41063 + 629856 * t)) (by omega))
    (iterStep (stepEq (y := (61595 + 944784 * t)) (by omega))
    (iterStep (stepEq (y := (92393 + 1417176 * t)) (by omega))
    (iterStep (stepEq (y := (138590 + 2125764 * t)) (by omega))
    (iterStep (stepEq (y := (69295 + 1062882 * t)) (by omega))
    (iterStep (stepEq (y := (103943 + 1594323 * t)) (by omega))
    (rfl)))))))))
  have hr : collatzStep^[8] (109502 + 1679616 * t) = (103943 + 1594323 * t) :=
    (iterStep (stepEq (y := (54751 + 839808 * t)) (by omega))
    (iterStep (stepEq (y := (82127 + 1259712 * t)) (by omega))
    (iterStep (stepEq (y := (123191 + 1889568 * t)) (by omega))
    (iterStep (stepEq (y := (184787 + 2834352 * t)) (by omega))
    (iterStep (stepEq (y := (277181 + 4251528 * t)) (by omega))
    (iterStep (stepEq (y := (415772 + 6377292 * t)) (by omega))
    (iterStep (stepEq (y := (207886 + 3188646 * t)) (by omega))
    (iterStep (stepEq (y := (103943 + 1594323 * t)) (by omega))
    (rfl)))))))))
  unfold Adjacent
  rw [show 4525 + 6561 * (16 + 256 * t) = (109501 + 1679616 * t) by omega,
      show 4526 + 6561 * (16 + 256 * t) = (109502 + 1679616 * t) by omega]
  exact meetLabel hp hl hr

theorem adjacent_8_100 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Adjacent P (100 + 256 * t) := by
  have hl : collatzStep^[8] (660625 + 1679616 * t) = (209027 + 531441 * t) :=
    (iterStep (stepEq (y := (990938 + 2519424 * t)) (by omega))
    (iterStep (stepEq (y := (495469 + 1259712 * t)) (by omega))
    (iterStep (stepEq (y := (743204 + 1889568 * t)) (by omega))
    (iterStep (stepEq (y := (371602 + 944784 * t)) (by omega))
    (iterStep (stepEq (y := (185801 + 472392 * t)) (by omega))
    (iterStep (stepEq (y := (278702 + 708588 * t)) (by omega))
    (iterStep (stepEq (y := (139351 + 354294 * t)) (by omega))
    (iterStep (stepEq (y := (209027 + 531441 * t)) (by omega))
    (rfl)))))))))
  have hr : collatzStep^[8] (660626 + 1679616 * t) = (209027 + 531441 * t) :=
    (iterStep (stepEq (y := (330313 + 839808 * t)) (by omega))
    (iterStep (stepEq (y := (495470 + 1259712 * t)) (by omega))
    (iterStep (stepEq (y := (247735 + 629856 * t)) (by omega))
    (iterStep (stepEq (y := (371603 + 944784 * t)) (by omega))
    (iterStep (stepEq (y := (557405 + 1417176 * t)) (by omega))
    (iterStep (stepEq (y := (836108 + 2125764 * t)) (by omega))
    (iterStep (stepEq (y := (418054 + 1062882 * t)) (by omega))
    (iterStep (stepEq (y := (209027 + 531441 * t)) (by omega))
    (rfl)))))))))
  unfold Adjacent
  rw [show 4525 + 6561 * (100 + 256 * t) = (660625 + 1679616 * t) by omega,
      show 4526 + 6561 * (100 + 256 * t) = (660626 + 1679616 * t) by omega]
  exact meetLabel hp hl hr

theorem adjacent_8_241 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Adjacent P (241 + 256 * t) := by
  have hl : collatzStep^[8] (1585726 + 1679616 * t) = (4515608 + 4782969 * t) :=
    (iterStep (stepEq (y := (792863 + 839808 * t)) (by omega))
    (iterStep (stepEq (y := (1189295 + 1259712 * t)) (by omega))
    (iterStep (stepEq (y := (1783943 + 1889568 * t)) (by omega))
    (iterStep (stepEq (y := (2675915 + 2834352 * t)) (by omega))
    (iterStep (stepEq (y := (4013873 + 4251528 * t)) (by omega))
    (iterStep (stepEq (y := (6020810 + 6377292 * t)) (by omega))
    (iterStep (stepEq (y := (3010405 + 3188646 * t)) (by omega))
    (iterStep (stepEq (y := (4515608 + 4782969 * t)) (by omega))
    (rfl)))))))))
  have hr : collatzStep^[8] (1585727 + 1679616 * t) = (4515608 + 4782969 * t) :=
    (iterStep (stepEq (y := (2378591 + 2519424 * t)) (by omega))
    (iterStep (stepEq (y := (3567887 + 3779136 * t)) (by omega))
    (iterStep (stepEq (y := (5351831 + 5668704 * t)) (by omega))
    (iterStep (stepEq (y := (8027747 + 8503056 * t)) (by omega))
    (iterStep (stepEq (y := (12041621 + 12754584 * t)) (by omega))
    (iterStep (stepEq (y := (18062432 + 19131876 * t)) (by omega))
    (iterStep (stepEq (y := (9031216 + 9565938 * t)) (by omega))
    (iterStep (stepEq (y := (4515608 + 4782969 * t)) (by omega))
    (rfl)))))))))
  unfold Adjacent
  rw [show 4525 + 6561 * (241 + 256 * t) = (1585726 + 1679616 * t) by omega,
      show 4526 + 6561 * (241 + 256 * t) = (1585727 + 1679616 * t) by omega]
  exact meetLabel hp hl hr

theorem adjacent_8_246 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Adjacent P (246 + 256 * t) := by
  have hl : collatzStep^[8] (1618531 + 1679616 * t) = (170705 + 177147 * t) :=
    (iterStep (stepEq (y := (2427797 + 2519424 * t)) (by omega))
    (iterStep (stepEq (y := (3641696 + 3779136 * t)) (by omega))
    (iterStep (stepEq (y := (1820848 + 1889568 * t)) (by omega))
    (iterStep (stepEq (y := (910424 + 944784 * t)) (by omega))
    (iterStep (stepEq (y := (455212 + 472392 * t)) (by omega))
    (iterStep (stepEq (y := (227606 + 236196 * t)) (by omega))
    (iterStep (stepEq (y := (113803 + 118098 * t)) (by omega))
    (iterStep (stepEq (y := (170705 + 177147 * t)) (by omega))
    (rfl)))))))))
  have hr : collatzStep^[8] (1618532 + 1679616 * t) = (170705 + 177147 * t) :=
    (iterStep (stepEq (y := (809266 + 839808 * t)) (by omega))
    (iterStep (stepEq (y := (404633 + 419904 * t)) (by omega))
    (iterStep (stepEq (y := (606950 + 629856 * t)) (by omega))
    (iterStep (stepEq (y := (303475 + 314928 * t)) (by omega))
    (iterStep (stepEq (y := (455213 + 472392 * t)) (by omega))
    (iterStep (stepEq (y := (682820 + 708588 * t)) (by omega))
    (iterStep (stepEq (y := (341410 + 354294 * t)) (by omega))
    (iterStep (stepEq (y := (170705 + 177147 * t)) (by omega))
    (rfl)))))))))
  unfold Adjacent
  rw [show 4525 + 6561 * (246 + 256 * t) = (1618531 + 1679616 * t) by omega,
      show 4526 + 6561 * (246 + 256 * t) = (1618532 + 1679616 * t) by omega]
  exact meetLabel hp hl hr

theorem adjacent_9_20 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Adjacent P (20 + 512 * t) := by
  have hl : collatzStep^[9] (135745 + 3359232 * t) = (21476 + 531441 * t) :=
    (iterStep (stepEq (y := (203618 + 5038848 * t)) (by omega))
    (iterStep (stepEq (y := (101809 + 2519424 * t)) (by omega))
    (iterStep (stepEq (y := (152714 + 3779136 * t)) (by omega))
    (iterStep (stepEq (y := (76357 + 1889568 * t)) (by omega))
    (iterStep (stepEq (y := (114536 + 2834352 * t)) (by omega))
    (iterStep (stepEq (y := (57268 + 1417176 * t)) (by omega))
    (iterStep (stepEq (y := (28634 + 708588 * t)) (by omega))
    (iterStep (stepEq (y := (14317 + 354294 * t)) (by omega))
    (iterStep (stepEq (y := (21476 + 531441 * t)) (by omega))
    (rfl))))))))))
  have hr : collatzStep^[9] (135746 + 3359232 * t) = (21476 + 531441 * t) :=
    (iterStep (stepEq (y := (67873 + 1679616 * t)) (by omega))
    (iterStep (stepEq (y := (101810 + 2519424 * t)) (by omega))
    (iterStep (stepEq (y := (50905 + 1259712 * t)) (by omega))
    (iterStep (stepEq (y := (76358 + 1889568 * t)) (by omega))
    (iterStep (stepEq (y := (38179 + 944784 * t)) (by omega))
    (iterStep (stepEq (y := (57269 + 1417176 * t)) (by omega))
    (iterStep (stepEq (y := (85904 + 2125764 * t)) (by omega))
    (iterStep (stepEq (y := (42952 + 1062882 * t)) (by omega))
    (iterStep (stepEq (y := (21476 + 531441 * t)) (by omega))
    (rfl))))))))))
  unfold Adjacent
  rw [show 4525 + 6561 * (20 + 512 * t) = (135745 + 3359232 * t) by omega,
      show 4526 + 6561 * (20 + 512 * t) = (135746 + 3359232 * t) by omega]
  exact meetLabel hp hl hr

theorem adjacent_9_49 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Adjacent P (49 + 512 * t) := by
  have hl : collatzStep^[9] (326014 + 3359232 * t) = (1392572 + 14348907 * t) :=
    (iterStep (stepEq (y := (163007 + 1679616 * t)) (by omega))
    (iterStep (stepEq (y := (244511 + 2519424 * t)) (by omega))
    (iterStep (stepEq (y := (366767 + 3779136 * t)) (by omega))
    (iterStep (stepEq (y := (550151 + 5668704 * t)) (by omega))
    (iterStep (stepEq (y := (825227 + 8503056 * t)) (by omega))
    (iterStep (stepEq (y := (1237841 + 12754584 * t)) (by omega))
    (iterStep (stepEq (y := (1856762 + 19131876 * t)) (by omega))
    (iterStep (stepEq (y := (928381 + 9565938 * t)) (by omega))
    (iterStep (stepEq (y := (1392572 + 14348907 * t)) (by omega))
    (rfl))))))))))
  have hr : collatzStep^[9] (326015 + 3359232 * t) = (1392572 + 14348907 * t) :=
    (iterStep (stepEq (y := (489023 + 5038848 * t)) (by omega))
    (iterStep (stepEq (y := (733535 + 7558272 * t)) (by omega))
    (iterStep (stepEq (y := (1100303 + 11337408 * t)) (by omega))
    (iterStep (stepEq (y := (1650455 + 17006112 * t)) (by omega))
    (iterStep (stepEq (y := (2475683 + 25509168 * t)) (by omega))
    (iterStep (stepEq (y := (3713525 + 38263752 * t)) (by omega))
    (iterStep (stepEq (y := (5570288 + 57395628 * t)) (by omega))
    (iterStep (stepEq (y := (2785144 + 28697814 * t)) (by omega))
    (iterStep (stepEq (y := (1392572 + 14348907 * t)) (by omega))
    (rfl))))))))))
  unfold Adjacent
  rw [show 4525 + 6561 * (49 + 512 * t) = (326014 + 3359232 * t) by omega,
      show 4526 + 6561 * (49 + 512 * t) = (326015 + 3359232 * t) by omega]
  exact meetLabel hp hl hr

theorem adjacent_9_164 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Adjacent P (164 + 512 * t) := by
  have hl : collatzStep^[9] (1080529 + 3359232 * t) = (512831 + 1594323 * t) :=
    (iterStep (stepEq (y := (1620794 + 5038848 * t)) (by omega))
    (iterStep (stepEq (y := (810397 + 2519424 * t)) (by omega))
    (iterStep (stepEq (y := (1215596 + 3779136 * t)) (by omega))
    (iterStep (stepEq (y := (607798 + 1889568 * t)) (by omega))
    (iterStep (stepEq (y := (303899 + 944784 * t)) (by omega))
    (iterStep (stepEq (y := (455849 + 1417176 * t)) (by omega))
    (iterStep (stepEq (y := (683774 + 2125764 * t)) (by omega))
    (iterStep (stepEq (y := (341887 + 1062882 * t)) (by omega))
    (iterStep (stepEq (y := (512831 + 1594323 * t)) (by omega))
    (rfl))))))))))
  have hr : collatzStep^[9] (1080530 + 3359232 * t) = (512831 + 1594323 * t) :=
    (iterStep (stepEq (y := (540265 + 1679616 * t)) (by omega))
    (iterStep (stepEq (y := (810398 + 2519424 * t)) (by omega))
    (iterStep (stepEq (y := (405199 + 1259712 * t)) (by omega))
    (iterStep (stepEq (y := (607799 + 1889568 * t)) (by omega))
    (iterStep (stepEq (y := (911699 + 2834352 * t)) (by omega))
    (iterStep (stepEq (y := (1367549 + 4251528 * t)) (by omega))
    (iterStep (stepEq (y := (2051324 + 6377292 * t)) (by omega))
    (iterStep (stepEq (y := (1025662 + 3188646 * t)) (by omega))
    (iterStep (stepEq (y := (512831 + 1594323 * t)) (by omega))
    (rfl))))))))))
  unfold Adjacent
  rw [show 4525 + 6561 * (164 + 512 * t) = (1080529 + 3359232 * t) by omega,
      show 4526 + 6561 * (164 + 512 * t) = (1080530 + 3359232 * t) by omega]
  exact meetLabel hp hl hr

theorem adjacent_9_208 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Adjacent P (208 + 512 * t) := by
  have hl : collatzStep^[9] (1369213 + 3359232 * t) = (1949528 + 4782969 * t) :=
    (iterStep (stepEq (y := (2053820 + 5038848 * t)) (by omega))
    (iterStep (stepEq (y := (1026910 + 2519424 * t)) (by omega))
    (iterStep (stepEq (y := (513455 + 1259712 * t)) (by omega))
    (iterStep (stepEq (y := (770183 + 1889568 * t)) (by omega))
    (iterStep (stepEq (y := (1155275 + 2834352 * t)) (by omega))
    (iterStep (stepEq (y := (1732913 + 4251528 * t)) (by omega))
    (iterStep (stepEq (y := (2599370 + 6377292 * t)) (by omega))
    (iterStep (stepEq (y := (1299685 + 3188646 * t)) (by omega))
    (iterStep (stepEq (y := (1949528 + 4782969 * t)) (by omega))
    (rfl))))))))))
  have hr : collatzStep^[9] (1369214 + 3359232 * t) = (1949528 + 4782969 * t) :=
    (iterStep (stepEq (y := (684607 + 1679616 * t)) (by omega))
    (iterStep (stepEq (y := (1026911 + 2519424 * t)) (by omega))
    (iterStep (stepEq (y := (1540367 + 3779136 * t)) (by omega))
    (iterStep (stepEq (y := (2310551 + 5668704 * t)) (by omega))
    (iterStep (stepEq (y := (3465827 + 8503056 * t)) (by omega))
    (iterStep (stepEq (y := (5198741 + 12754584 * t)) (by omega))
    (iterStep (stepEq (y := (7798112 + 19131876 * t)) (by omega))
    (iterStep (stepEq (y := (3899056 + 9565938 * t)) (by omega))
    (iterStep (stepEq (y := (1949528 + 4782969 * t)) (by omega))
    (rfl))))))))))
  unfold Adjacent
  rw [show 4525 + 6561 * (208 + 512 * t) = (1369213 + 3359232 * t) by omega,
      show 4526 + 6561 * (208 + 512 * t) = (1369214 + 3359232 * t) by omega]
  exact meetLabel hp hl hr

theorem adjacent_9_227 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Adjacent P (227 + 512 * t) := by
  have hl : collatzStep^[9] (1493872 + 3359232 * t) = (78779 + 177147 * t) :=
    (iterStep (stepEq (y := (746936 + 1679616 * t)) (by omega))
    (iterStep (stepEq (y := (373468 + 839808 * t)) (by omega))
    (iterStep (stepEq (y := (186734 + 419904 * t)) (by omega))
    (iterStep (stepEq (y := (93367 + 209952 * t)) (by omega))
    (iterStep (stepEq (y := (140051 + 314928 * t)) (by omega))
    (iterStep (stepEq (y := (210077 + 472392 * t)) (by omega))
    (iterStep (stepEq (y := (315116 + 708588 * t)) (by omega))
    (iterStep (stepEq (y := (157558 + 354294 * t)) (by omega))
    (iterStep (stepEq (y := (78779 + 177147 * t)) (by omega))
    (rfl))))))))))
  have hr : collatzStep^[9] (1493873 + 3359232 * t) = (78779 + 177147 * t) :=
    (iterStep (stepEq (y := (2240810 + 5038848 * t)) (by omega))
    (iterStep (stepEq (y := (1120405 + 2519424 * t)) (by omega))
    (iterStep (stepEq (y := (1680608 + 3779136 * t)) (by omega))
    (iterStep (stepEq (y := (840304 + 1889568 * t)) (by omega))
    (iterStep (stepEq (y := (420152 + 944784 * t)) (by omega))
    (iterStep (stepEq (y := (210076 + 472392 * t)) (by omega))
    (iterStep (stepEq (y := (105038 + 236196 * t)) (by omega))
    (iterStep (stepEq (y := (52519 + 118098 * t)) (by omega))
    (iterStep (stepEq (y := (78779 + 177147 * t)) (by omega))
    (rfl))))))))))
  unfold Adjacent
  rw [show 4525 + 6561 * (227 + 512 * t) = (1493872 + 3359232 * t) by omega,
      show 4526 + 6561 * (227 + 512 * t) = (1493873 + 3359232 * t) by omega]
  exact meetLabel hp hl hr

theorem adjacent_9_438 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Adjacent P (438 + 512 * t) := by
  have hl : collatzStep^[9] (2878243 + 3359232 * t) = (455348 + 531441 * t) :=
    (iterStep (stepEq (y := (4317365 + 5038848 * t)) (by omega))
    (iterStep (stepEq (y := (6476048 + 7558272 * t)) (by omega))
    (iterStep (stepEq (y := (3238024 + 3779136 * t)) (by omega))
    (iterStep (stepEq (y := (1619012 + 1889568 * t)) (by omega))
    (iterStep (stepEq (y := (809506 + 944784 * t)) (by omega))
    (iterStep (stepEq (y := (404753 + 472392 * t)) (by omega))
    (iterStep (stepEq (y := (607130 + 708588 * t)) (by omega))
    (iterStep (stepEq (y := (303565 + 354294 * t)) (by omega))
    (iterStep (stepEq (y := (455348 + 531441 * t)) (by omega))
    (rfl))))))))))
  have hr : collatzStep^[9] (2878244 + 3359232 * t) = (455348 + 531441 * t) :=
    (iterStep (stepEq (y := (1439122 + 1679616 * t)) (by omega))
    (iterStep (stepEq (y := (719561 + 839808 * t)) (by omega))
    (iterStep (stepEq (y := (1079342 + 1259712 * t)) (by omega))
    (iterStep (stepEq (y := (539671 + 629856 * t)) (by omega))
    (iterStep (stepEq (y := (809507 + 944784 * t)) (by omega))
    (iterStep (stepEq (y := (1214261 + 1417176 * t)) (by omega))
    (iterStep (stepEq (y := (1821392 + 2125764 * t)) (by omega))
    (iterStep (stepEq (y := (910696 + 1062882 * t)) (by omega))
    (iterStep (stepEq (y := (455348 + 531441 * t)) (by omega))
    (rfl))))))))))
  unfold Adjacent
  rw [show 4525 + 6561 * (438 + 512 * t) = (2878243 + 3359232 * t) by omega,
      show 4526 + 6561 * (438 + 512 * t) = (2878244 + 3359232 * t) by omega]
  exact meetLabel hp hl hr

theorem adjacent_10_54 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Adjacent P (54 + 1024 * t) := by
  have hl : collatzStep^[10] (358819 + 6718464 * t) = (85151 + 1594323 * t) :=
    (iterStep (stepEq (y := (538229 + 10077696 * t)) (by omega))
    (iterStep (stepEq (y := (807344 + 15116544 * t)) (by omega))
    (iterStep (stepEq (y := (403672 + 7558272 * t)) (by omega))
    (iterStep (stepEq (y := (201836 + 3779136 * t)) (by omega))
    (iterStep (stepEq (y := (100918 + 1889568 * t)) (by omega))
    (iterStep (stepEq (y := (50459 + 944784 * t)) (by omega))
    (iterStep (stepEq (y := (75689 + 1417176 * t)) (by omega))
    (iterStep (stepEq (y := (113534 + 2125764 * t)) (by omega))
    (iterStep (stepEq (y := (56767 + 1062882 * t)) (by omega))
    (iterStep (stepEq (y := (85151 + 1594323 * t)) (by omega))
    (rfl)))))))))))
  have hr : collatzStep^[10] (358820 + 6718464 * t) = (85151 + 1594323 * t) :=
    (iterStep (stepEq (y := (179410 + 3359232 * t)) (by omega))
    (iterStep (stepEq (y := (89705 + 1679616 * t)) (by omega))
    (iterStep (stepEq (y := (134558 + 2519424 * t)) (by omega))
    (iterStep (stepEq (y := (67279 + 1259712 * t)) (by omega))
    (iterStep (stepEq (y := (100919 + 1889568 * t)) (by omega))
    (iterStep (stepEq (y := (151379 + 2834352 * t)) (by omega))
    (iterStep (stepEq (y := (227069 + 4251528 * t)) (by omega))
    (iterStep (stepEq (y := (340604 + 6377292 * t)) (by omega))
    (iterStep (stepEq (y := (170302 + 3188646 * t)) (by omega))
    (iterStep (stepEq (y := (85151 + 1594323 * t)) (by omega))
    (rfl)))))))))))
  unfold Adjacent
  rw [show 4525 + 6561 * (54 + 1024 * t) = (358819 + 6718464 * t) by omega,
      show 4526 + 6561 * (54 + 1024 * t) = (358820 + 6718464 * t) by omega]
  exact meetLabel hp hl hr

theorem adjacent_10_172 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Adjacent P (172 + 1024 * t) := by
  have hl : collatzStep^[10] (1133017 + 6718464 * t) = (89624 + 531441 * t) :=
    (iterStep (stepEq (y := (1699526 + 10077696 * t)) (by omega))
    (iterStep (stepEq (y := (849763 + 5038848 * t)) (by omega))
    (iterStep (stepEq (y := (1274645 + 7558272 * t)) (by omega))
    (iterStep (stepEq (y := (1911968 + 11337408 * t)) (by omega))
    (iterStep (stepEq (y := (955984 + 5668704 * t)) (by omega))
    (iterStep (stepEq (y := (477992 + 2834352 * t)) (by omega))
    (iterStep (stepEq (y := (238996 + 1417176 * t)) (by omega))
    (iterStep (stepEq (y := (119498 + 708588 * t)) (by omega))
    (iterStep (stepEq (y := (59749 + 354294 * t)) (by omega))
    (iterStep (stepEq (y := (89624 + 531441 * t)) (by omega))
    (rfl)))))))))))
  have hr : collatzStep^[10] (1133018 + 6718464 * t) = (89624 + 531441 * t) :=
    (iterStep (stepEq (y := (566509 + 3359232 * t)) (by omega))
    (iterStep (stepEq (y := (849764 + 5038848 * t)) (by omega))
    (iterStep (stepEq (y := (424882 + 2519424 * t)) (by omega))
    (iterStep (stepEq (y := (212441 + 1259712 * t)) (by omega))
    (iterStep (stepEq (y := (318662 + 1889568 * t)) (by omega))
    (iterStep (stepEq (y := (159331 + 944784 * t)) (by omega))
    (iterStep (stepEq (y := (238997 + 1417176 * t)) (by omega))
    (iterStep (stepEq (y := (358496 + 2125764 * t)) (by omega))
    (iterStep (stepEq (y := (179248 + 1062882 * t)) (by omega))
    (iterStep (stepEq (y := (89624 + 531441 * t)) (by omega))
    (rfl)))))))))))
  unfold Adjacent
  rw [show 4525 + 6561 * (172 + 1024 * t) = (1133017 + 6718464 * t) by omega,
      show 4526 + 6561 * (172 + 1024 * t) = (1133018 + 6718464 * t) by omega]
  exact meetLabel hp hl hr

theorem adjacent_10_381 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Adjacent P (381 + 1024 * t) := by
  have hl : collatzStep^[10] (2504266 + 6718464 * t) = (198092 + 531441 * t) :=
    (iterStep (stepEq (y := (1252133 + 3359232 * t)) (by omega))
    (iterStep (stepEq (y := (1878200 + 5038848 * t)) (by omega))
    (iterStep (stepEq (y := (939100 + 2519424 * t)) (by omega))
    (iterStep (stepEq (y := (469550 + 1259712 * t)) (by omega))
    (iterStep (stepEq (y := (234775 + 629856 * t)) (by omega))
    (iterStep (stepEq (y := (352163 + 944784 * t)) (by omega))
    (iterStep (stepEq (y := (528245 + 1417176 * t)) (by omega))
    (iterStep (stepEq (y := (792368 + 2125764 * t)) (by omega))
    (iterStep (stepEq (y := (396184 + 1062882 * t)) (by omega))
    (iterStep (stepEq (y := (198092 + 531441 * t)) (by omega))
    (rfl)))))))))))
  have hr : collatzStep^[10] (2504267 + 6718464 * t) = (198092 + 531441 * t) :=
    (iterStep (stepEq (y := (3756401 + 10077696 * t)) (by omega))
    (iterStep (stepEq (y := (5634602 + 15116544 * t)) (by omega))
    (iterStep (stepEq (y := (2817301 + 7558272 * t)) (by omega))
    (iterStep (stepEq (y := (4225952 + 11337408 * t)) (by omega))
    (iterStep (stepEq (y := (2112976 + 5668704 * t)) (by omega))
    (iterStep (stepEq (y := (1056488 + 2834352 * t)) (by omega))
    (iterStep (stepEq (y := (528244 + 1417176 * t)) (by omega))
    (iterStep (stepEq (y := (264122 + 708588 * t)) (by omega))
    (iterStep (stepEq (y := (132061 + 354294 * t)) (by omega))
    (iterStep (stepEq (y := (198092 + 531441 * t)) (by omega))
    (rfl)))))))))))
  unfold Adjacent
  rw [show 4525 + 6561 * (381 + 1024 * t) = (2504266 + 6718464 * t) by omega,
      show 4526 + 6561 * (381 + 1024 * t) = (2504267 + 6718464 * t) by omega]
  exact meetLabel hp hl hr

theorem adjacent_10_548 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Adjacent P (548 + 1024 * t) := by
  have hl : collatzStep^[10] (3599953 + 6718464 * t) = (2562860 + 4782969 * t) :=
    (iterStep (stepEq (y := (5399930 + 10077696 * t)) (by omega))
    (iterStep (stepEq (y := (2699965 + 5038848 * t)) (by omega))
    (iterStep (stepEq (y := (4049948 + 7558272 * t)) (by omega))
    (iterStep (stepEq (y := (2024974 + 3779136 * t)) (by omega))
    (iterStep (stepEq (y := (1012487 + 1889568 * t)) (by omega))
    (iterStep (stepEq (y := (1518731 + 2834352 * t)) (by omega))
    (iterStep (stepEq (y := (2278097 + 4251528 * t)) (by omega))
    (iterStep (stepEq (y := (3417146 + 6377292 * t)) (by omega))
    (iterStep (stepEq (y := (1708573 + 3188646 * t)) (by omega))
    (iterStep (stepEq (y := (2562860 + 4782969 * t)) (by omega))
    (rfl)))))))))))
  have hr : collatzStep^[10] (3599954 + 6718464 * t) = (2562860 + 4782969 * t) :=
    (iterStep (stepEq (y := (1799977 + 3359232 * t)) (by omega))
    (iterStep (stepEq (y := (2699966 + 5038848 * t)) (by omega))
    (iterStep (stepEq (y := (1349983 + 2519424 * t)) (by omega))
    (iterStep (stepEq (y := (2024975 + 3779136 * t)) (by omega))
    (iterStep (stepEq (y := (3037463 + 5668704 * t)) (by omega))
    (iterStep (stepEq (y := (4556195 + 8503056 * t)) (by omega))
    (iterStep (stepEq (y := (6834293 + 12754584 * t)) (by omega))
    (iterStep (stepEq (y := (10251440 + 19131876 * t)) (by omega))
    (iterStep (stepEq (y := (5125720 + 9565938 * t)) (by omega))
    (iterStep (stepEq (y := (2562860 + 4782969 * t)) (by omega))
    (rfl)))))))))))
  unfold Adjacent
  rw [show 4525 + 6561 * (548 + 1024 * t) = (3599953 + 6718464 * t) by omega,
      show 4526 + 6561 * (548 + 1024 * t) = (3599954 + 6718464 * t) by omega]
  exact meetLabel hp hl hr

theorem adjacent_10_587 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Adjacent P (587 + 1024 * t) := by
  have hl : collatzStep^[10] (3855832 + 6718464 * t) = (305003 + 531441 * t) :=
    (iterStep (stepEq (y := (1927916 + 3359232 * t)) (by omega))
    (iterStep (stepEq (y := (963958 + 1679616 * t)) (by omega))
    (iterStep (stepEq (y := (481979 + 839808 * t)) (by omega))
    (iterStep (stepEq (y := (722969 + 1259712 * t)) (by omega))
    (iterStep (stepEq (y := (1084454 + 1889568 * t)) (by omega))
    (iterStep (stepEq (y := (542227 + 944784 * t)) (by omega))
    (iterStep (stepEq (y := (813341 + 1417176 * t)) (by omega))
    (iterStep (stepEq (y := (1220012 + 2125764 * t)) (by omega))
    (iterStep (stepEq (y := (610006 + 1062882 * t)) (by omega))
    (iterStep (stepEq (y := (305003 + 531441 * t)) (by omega))
    (rfl)))))))))))
  have hr : collatzStep^[10] (3855833 + 6718464 * t) = (305003 + 531441 * t) :=
    (iterStep (stepEq (y := (5783750 + 10077696 * t)) (by omega))
    (iterStep (stepEq (y := (2891875 + 5038848 * t)) (by omega))
    (iterStep (stepEq (y := (4337813 + 7558272 * t)) (by omega))
    (iterStep (stepEq (y := (6506720 + 11337408 * t)) (by omega))
    (iterStep (stepEq (y := (3253360 + 5668704 * t)) (by omega))
    (iterStep (stepEq (y := (1626680 + 2834352 * t)) (by omega))
    (iterStep (stepEq (y := (813340 + 1417176 * t)) (by omega))
    (iterStep (stepEq (y := (406670 + 708588 * t)) (by omega))
    (iterStep (stepEq (y := (203335 + 354294 * t)) (by omega))
    (iterStep (stepEq (y := (305003 + 531441 * t)) (by omega))
    (rfl)))))))))))
  unfold Adjacent
  rw [show 4525 + 6561 * (587 + 1024 * t) = (3855832 + 6718464 * t) by omega,
      show 4526 + 6561 * (587 + 1024 * t) = (3855833 + 6718464 * t) by omega]
  exact meetLabel hp hl hr

theorem adjacent_10_611 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Adjacent P (611 + 1024 * t) := by
  have hl : collatzStep^[10] (4013296 + 6718464 * t) = (317459 + 531441 * t) :=
    (iterStep (stepEq (y := (2006648 + 3359232 * t)) (by omega))
    (iterStep (stepEq (y := (1003324 + 1679616 * t)) (by omega))
    (iterStep (stepEq (y := (501662 + 839808 * t)) (by omega))
    (iterStep (stepEq (y := (250831 + 419904 * t)) (by omega))
    (iterStep (stepEq (y := (376247 + 629856 * t)) (by omega))
    (iterStep (stepEq (y := (564371 + 944784 * t)) (by omega))
    (iterStep (stepEq (y := (846557 + 1417176 * t)) (by omega))
    (iterStep (stepEq (y := (1269836 + 2125764 * t)) (by omega))
    (iterStep (stepEq (y := (634918 + 1062882 * t)) (by omega))
    (iterStep (stepEq (y := (317459 + 531441 * t)) (by omega))
    (rfl)))))))))))
  have hr : collatzStep^[10] (4013297 + 6718464 * t) = (317459 + 531441 * t) :=
    (iterStep (stepEq (y := (6019946 + 10077696 * t)) (by omega))
    (iterStep (stepEq (y := (3009973 + 5038848 * t)) (by omega))
    (iterStep (stepEq (y := (4514960 + 7558272 * t)) (by omega))
    (iterStep (stepEq (y := (2257480 + 3779136 * t)) (by omega))
    (iterStep (stepEq (y := (1128740 + 1889568 * t)) (by omega))
    (iterStep (stepEq (y := (564370 + 944784 * t)) (by omega))
    (iterStep (stepEq (y := (282185 + 472392 * t)) (by omega))
    (iterStep (stepEq (y := (423278 + 708588 * t)) (by omega))
    (iterStep (stepEq (y := (211639 + 354294 * t)) (by omega))
    (iterStep (stepEq (y := (317459 + 531441 * t)) (by omega))
    (rfl)))))))))))
  unfold Adjacent
  rw [show 4525 + 6561 * (611 + 1024 * t) = (4013296 + 6718464 * t) by omega,
      show 4526 + 6561 * (611 + 1024 * t) = (4013297 + 6718464 * t) by omega]
  exact meetLabel hp hl hr

theorem adjacent_10_660 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Adjacent P (660 + 1024 * t) := by
  have hl : collatzStep^[10] (4334785 + 6718464 * t) = (1028666 + 1594323 * t) :=
    (iterStep (stepEq (y := (6502178 + 10077696 * t)) (by omega))
    (iterStep (stepEq (y := (3251089 + 5038848 * t)) (by omega))
    (iterStep (stepEq (y := (4876634 + 7558272 * t)) (by omega))
    (iterStep (stepEq (y := (2438317 + 3779136 * t)) (by omega))
    (iterStep (stepEq (y := (3657476 + 5668704 * t)) (by omega))
    (iterStep (stepEq (y := (1828738 + 2834352 * t)) (by omega))
    (iterStep (stepEq (y := (914369 + 1417176 * t)) (by omega))
    (iterStep (stepEq (y := (1371554 + 2125764 * t)) (by omega))
    (iterStep (stepEq (y := (685777 + 1062882 * t)) (by omega))
    (iterStep (stepEq (y := (1028666 + 1594323 * t)) (by omega))
    (rfl)))))))))))
  have hr : collatzStep^[10] (4334786 + 6718464 * t) = (1028666 + 1594323 * t) :=
    (iterStep (stepEq (y := (2167393 + 3359232 * t)) (by omega))
    (iterStep (stepEq (y := (3251090 + 5038848 * t)) (by omega))
    (iterStep (stepEq (y := (1625545 + 2519424 * t)) (by omega))
    (iterStep (stepEq (y := (2438318 + 3779136 * t)) (by omega))
    (iterStep (stepEq (y := (1219159 + 1889568 * t)) (by omega))
    (iterStep (stepEq (y := (1828739 + 2834352 * t)) (by omega))
    (iterStep (stepEq (y := (2743109 + 4251528 * t)) (by omega))
    (iterStep (stepEq (y := (4114664 + 6377292 * t)) (by omega))
    (iterStep (stepEq (y := (2057332 + 3188646 * t)) (by omega))
    (iterStep (stepEq (y := (1028666 + 1594323 * t)) (by omega))
    (rfl)))))))))))
  unfold Adjacent
  rw [show 4525 + 6561 * (660 + 1024 * t) = (4334785 + 6718464 * t) by omega,
      show 4526 + 6561 * (660 + 1024 * t) = (4334786 + 6718464 * t) by omega]
  exact meetLabel hp hl hr

theorem adjacent_10_790 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Adjacent P (790 + 1024 * t) := by
  have hl : collatzStep^[10] (5187715 + 6718464 * t) = (410357 + 531441 * t) :=
    (iterStep (stepEq (y := (7781573 + 10077696 * t)) (by omega))
    (iterStep (stepEq (y := (11672360 + 15116544 * t)) (by omega))
    (iterStep (stepEq (y := (5836180 + 7558272 * t)) (by omega))
    (iterStep (stepEq (y := (2918090 + 3779136 * t)) (by omega))
    (iterStep (stepEq (y := (1459045 + 1889568 * t)) (by omega))
    (iterStep (stepEq (y := (2188568 + 2834352 * t)) (by omega))
    (iterStep (stepEq (y := (1094284 + 1417176 * t)) (by omega))
    (iterStep (stepEq (y := (547142 + 708588 * t)) (by omega))
    (iterStep (stepEq (y := (273571 + 354294 * t)) (by omega))
    (iterStep (stepEq (y := (410357 + 531441 * t)) (by omega))
    (rfl)))))))))))
  have hr : collatzStep^[10] (5187716 + 6718464 * t) = (410357 + 531441 * t) :=
    (iterStep (stepEq (y := (2593858 + 3359232 * t)) (by omega))
    (iterStep (stepEq (y := (1296929 + 1679616 * t)) (by omega))
    (iterStep (stepEq (y := (1945394 + 2519424 * t)) (by omega))
    (iterStep (stepEq (y := (972697 + 1259712 * t)) (by omega))
    (iterStep (stepEq (y := (1459046 + 1889568 * t)) (by omega))
    (iterStep (stepEq (y := (729523 + 944784 * t)) (by omega))
    (iterStep (stepEq (y := (1094285 + 1417176 * t)) (by omega))
    (iterStep (stepEq (y := (1641428 + 2125764 * t)) (by omega))
    (iterStep (stepEq (y := (820714 + 1062882 * t)) (by omega))
    (iterStep (stepEq (y := (410357 + 531441 * t)) (by omega))
    (rfl)))))))))))
  unfold Adjacent
  rw [show 4525 + 6561 * (790 + 1024 * t) = (5187715 + 6718464 * t) by omega,
      show 4526 + 6561 * (790 + 1024 * t) = (5187716 + 6718464 * t) by omega]
  exact meetLabel hp hl hr

theorem adjacent_10_848 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Adjacent P (848 + 1024 * t) := by
  have hl : collatzStep^[10] (5568253 + 6718464 * t) = (11892359 + 14348907 * t) :=
    (iterStep (stepEq (y := (8352380 + 10077696 * t)) (by omega))
    (iterStep (stepEq (y := (4176190 + 5038848 * t)) (by omega))
    (iterStep (stepEq (y := (2088095 + 2519424 * t)) (by omega))
    (iterStep (stepEq (y := (3132143 + 3779136 * t)) (by omega))
    (iterStep (stepEq (y := (4698215 + 5668704 * t)) (by omega))
    (iterStep (stepEq (y := (7047323 + 8503056 * t)) (by omega))
    (iterStep (stepEq (y := (10570985 + 12754584 * t)) (by omega))
    (iterStep (stepEq (y := (15856478 + 19131876 * t)) (by omega))
    (iterStep (stepEq (y := (7928239 + 9565938 * t)) (by omega))
    (iterStep (stepEq (y := (11892359 + 14348907 * t)) (by omega))
    (rfl)))))))))))
  have hr : collatzStep^[10] (5568254 + 6718464 * t) = (11892359 + 14348907 * t) :=
    (iterStep (stepEq (y := (2784127 + 3359232 * t)) (by omega))
    (iterStep (stepEq (y := (4176191 + 5038848 * t)) (by omega))
    (iterStep (stepEq (y := (6264287 + 7558272 * t)) (by omega))
    (iterStep (stepEq (y := (9396431 + 11337408 * t)) (by omega))
    (iterStep (stepEq (y := (14094647 + 17006112 * t)) (by omega))
    (iterStep (stepEq (y := (21141971 + 25509168 * t)) (by omega))
    (iterStep (stepEq (y := (31712957 + 38263752 * t)) (by omega))
    (iterStep (stepEq (y := (47569436 + 57395628 * t)) (by omega))
    (iterStep (stepEq (y := (23784718 + 28697814 * t)) (by omega))
    (iterStep (stepEq (y := (11892359 + 14348907 * t)) (by omega))
    (rfl)))))))))))
  unfold Adjacent
  rw [show 4525 + 6561 * (848 + 1024 * t) = (5568253 + 6718464 * t) by omega,
      show 4526 + 6561 * (848 + 1024 * t) = (5568254 + 6718464 * t) by omega]
  exact meetLabel hp hl hr

theorem adjacent_10_945 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Adjacent P (945 + 1024 * t) := by
  have hl : collatzStep^[10] (6204670 + 6718464 * t) = (39754739 + 43046721 * t) :=
    (iterStep (stepEq (y := (3102335 + 3359232 * t)) (by omega))
    (iterStep (stepEq (y := (4653503 + 5038848 * t)) (by omega))
    (iterStep (stepEq (y := (6980255 + 7558272 * t)) (by omega))
    (iterStep (stepEq (y := (10470383 + 11337408 * t)) (by omega))
    (iterStep (stepEq (y := (15705575 + 17006112 * t)) (by omega))
    (iterStep (stepEq (y := (23558363 + 25509168 * t)) (by omega))
    (iterStep (stepEq (y := (35337545 + 38263752 * t)) (by omega))
    (iterStep (stepEq (y := (53006318 + 57395628 * t)) (by omega))
    (iterStep (stepEq (y := (26503159 + 28697814 * t)) (by omega))
    (iterStep (stepEq (y := (39754739 + 43046721 * t)) (by omega))
    (rfl)))))))))))
  have hr : collatzStep^[10] (6204671 + 6718464 * t) = (39754739 + 43046721 * t) :=
    (iterStep (stepEq (y := (9307007 + 10077696 * t)) (by omega))
    (iterStep (stepEq (y := (13960511 + 15116544 * t)) (by omega))
    (iterStep (stepEq (y := (20940767 + 22674816 * t)) (by omega))
    (iterStep (stepEq (y := (31411151 + 34012224 * t)) (by omega))
    (iterStep (stepEq (y := (47116727 + 51018336 * t)) (by omega))
    (iterStep (stepEq (y := (70675091 + 76527504 * t)) (by omega))
    (iterStep (stepEq (y := (106012637 + 114791256 * t)) (by omega))
    (iterStep (stepEq (y := (159018956 + 172186884 * t)) (by omega))
    (iterStep (stepEq (y := (79509478 + 86093442 * t)) (by omega))
    (iterStep (stepEq (y := (39754739 + 43046721 * t)) (by omega))
    (rfl)))))))))))
  unfold Adjacent
  rw [show 4525 + 6561 * (945 + 1024 * t) = (6204670 + 6718464 * t) by omega,
      show 4526 + 6561 * (945 + 1024 * t) = (6204671 + 6718464 * t) by omega]
  exact meetLabel hp hl hr

theorem adjacent_10_990 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Adjacent P (990 + 1024 * t) := by
  have hl : collatzStep^[10] (6499915 + 6718464 * t) = (514154 + 531441 * t) :=
    (iterStep (stepEq (y := (9749873 + 10077696 * t)) (by omega))
    (iterStep (stepEq (y := (14624810 + 15116544 * t)) (by omega))
    (iterStep (stepEq (y := (7312405 + 7558272 * t)) (by omega))
    (iterStep (stepEq (y := (10968608 + 11337408 * t)) (by omega))
    (iterStep (stepEq (y := (5484304 + 5668704 * t)) (by omega))
    (iterStep (stepEq (y := (2742152 + 2834352 * t)) (by omega))
    (iterStep (stepEq (y := (1371076 + 1417176 * t)) (by omega))
    (iterStep (stepEq (y := (685538 + 708588 * t)) (by omega))
    (iterStep (stepEq (y := (342769 + 354294 * t)) (by omega))
    (iterStep (stepEq (y := (514154 + 531441 * t)) (by omega))
    (rfl)))))))))))
  have hr : collatzStep^[10] (6499916 + 6718464 * t) = (514154 + 531441 * t) :=
    (iterStep (stepEq (y := (3249958 + 3359232 * t)) (by omega))
    (iterStep (stepEq (y := (1624979 + 1679616 * t)) (by omega))
    (iterStep (stepEq (y := (2437469 + 2519424 * t)) (by omega))
    (iterStep (stepEq (y := (3656204 + 3779136 * t)) (by omega))
    (iterStep (stepEq (y := (1828102 + 1889568 * t)) (by omega))
    (iterStep (stepEq (y := (914051 + 944784 * t)) (by omega))
    (iterStep (stepEq (y := (1371077 + 1417176 * t)) (by omega))
    (iterStep (stepEq (y := (2056616 + 2125764 * t)) (by omega))
    (iterStep (stepEq (y := (1028308 + 1062882 * t)) (by omega))
    (iterStep (stepEq (y := (514154 + 531441 * t)) (by omega))
    (rfl)))))))))))
  unfold Adjacent
  rw [show 4525 + 6561 * (990 + 1024 * t) = (6499915 + 6718464 * t) by omega,
      show 4526 + 6561 * (990 + 1024 * t) = (6499916 + 6718464 * t) by omega]
  exact meetLabel hp hl hr

/-- Disjoint symbolic progression certificates (depth ≤ 10). -/
def adjacentCovered (k : ℕ) : Prop :=
  (∃ t : ℕ, k = 7 + 8 * t) ∨
  (∃ t : ℕ, k = 5 + 16 * t) ∨
  (∃ t : ℕ, k = 9 + 32 * t) ∨
  (∃ t : ℕ, k = 24 + 32 * t) ∨
  (∃ t : ℕ, k = 0 + 64 * t) ∨
  (∃ t : ℕ, k = 1 + 64 * t) ∨
  (∃ t : ℕ, k = 4 + 128 * t) ∨
  (∃ t : ℕ, k = 17 + 128 * t) ∨
  (∃ t : ℕ, k = 112 + 128 * t) ∨
  (∃ t : ℕ, k = 16 + 256 * t) ∨
  (∃ t : ℕ, k = 100 + 256 * t) ∨
  (∃ t : ℕ, k = 241 + 256 * t) ∨
  (∃ t : ℕ, k = 246 + 256 * t) ∨
  (∃ t : ℕ, k = 20 + 512 * t) ∨
  (∃ t : ℕ, k = 49 + 512 * t) ∨
  (∃ t : ℕ, k = 164 + 512 * t) ∨
  (∃ t : ℕ, k = 208 + 512 * t) ∨
  (∃ t : ℕ, k = 227 + 512 * t) ∨
  (∃ t : ℕ, k = 438 + 512 * t) ∨
  (∃ t : ℕ, k = 54 + 1024 * t) ∨
  (∃ t : ℕ, k = 172 + 1024 * t) ∨
  (∃ t : ℕ, k = 381 + 1024 * t) ∨
  (∃ t : ℕ, k = 548 + 1024 * t) ∨
  (∃ t : ℕ, k = 587 + 1024 * t) ∨
  (∃ t : ℕ, k = 611 + 1024 * t) ∨
  (∃ t : ℕ, k = 660 + 1024 * t) ∨
  (∃ t : ℕ, k = 790 + 1024 * t) ∨
  (∃ t : ℕ, k = 848 + 1024 * t) ∨
  (∃ t : ℕ, k = 945 + 1024 * t) ∨
  (∃ t : ℕ, k = 990 + 1024 * t)

theorem adjacent_covered_sound {P : ℕ → Prop} (hp : Invariant P)
    (k : ℕ) (h : adjacentCovered k) : Adjacent P k := by
  unfold adjacentCovered at h
  rcases h with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact adjacent_3_7 hp t
  · exact adjacent_4_5 hp t
  · exact adjacent_5_9 hp t
  · exact adjacent_5_24 hp t
  · exact adjacent_6_0 hp t
  · exact adjacent_6_1 hp t
  · exact adjacent_7_4 hp t
  · exact adjacent_7_17 hp t
  · exact adjacent_7_112 hp t
  · exact adjacent_8_16 hp t
  · exact adjacent_8_100 hp t
  · exact adjacent_8_241 hp t
  · exact adjacent_8_246 hp t
  · exact adjacent_9_20 hp t
  · exact adjacent_9_49 hp t
  · exact adjacent_9_164 hp t
  · exact adjacent_9_208 hp t
  · exact adjacent_9_227 hp t
  · exact adjacent_9_438 hp t
  · exact adjacent_10_54 hp t
  · exact adjacent_10_172 hp t
  · exact adjacent_10_381 hp t
  · exact adjacent_10_548 hp t
  · exact adjacent_10_587 hp t
  · exact adjacent_10_611 hp t
  · exact adjacent_10_660 hp t
  · exact adjacent_10_790 hp t
  · exact adjacent_10_848 hp t
  · exact adjacent_10_945 hp t
  · exact adjacent_10_990 hp t

theorem profile_11_1239 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Profile P (1239 + 2048 * t) := by
  have hl : collatzStep^[15] (178426 + 294912 * t) = (11909 + 19683 * t) :=
    (iterStep (stepEq (y := (89213 + 147456 * t)) (by omega))
    (iterStep (stepEq (y := (133820 + 221184 * t)) (by omega))
    (iterStep (stepEq (y := (66910 + 110592 * t)) (by omega))
    (iterStep (stepEq (y := (33455 + 55296 * t)) (by omega))
    (iterStep (stepEq (y := (50183 + 82944 * t)) (by omega))
    (iterStep (stepEq (y := (75275 + 124416 * t)) (by omega))
    (iterStep (stepEq (y := (112913 + 186624 * t)) (by omega))
    (iterStep (stepEq (y := (169370 + 279936 * t)) (by omega))
    (iterStep (stepEq (y := (84685 + 139968 * t)) (by omega))
    (iterStep (stepEq (y := (127028 + 209952 * t)) (by omega))
    (iterStep (stepEq (y := (63514 + 104976 * t)) (by omega))
    (iterStep (stepEq (y := (31757 + 52488 * t)) (by omega))
    (iterStep (stepEq (y := (47636 + 78732 * t)) (by omega))
    (iterStep (stepEq (y := (23818 + 39366 * t)) (by omega))
    (iterStep (stepEq (y := (11909 + 19683 * t)) (by omega))
    (rfl))))))))))))))))
  have hr : collatzStep^[15] (1605833 + 2654208 * t) = (11909 + 19683 * t) :=
    (iterStep (stepEq (y := (2408750 + 3981312 * t)) (by omega))
    (iterStep (stepEq (y := (1204375 + 1990656 * t)) (by omega))
    (iterStep (stepEq (y := (1806563 + 2985984 * t)) (by omega))
    (iterStep (stepEq (y := (2709845 + 4478976 * t)) (by omega))
    (iterStep (stepEq (y := (4064768 + 6718464 * t)) (by omega))
    (iterStep (stepEq (y := (2032384 + 3359232 * t)) (by omega))
    (iterStep (stepEq (y := (1016192 + 1679616 * t)) (by omega))
    (iterStep (stepEq (y := (508096 + 839808 * t)) (by omega))
    (iterStep (stepEq (y := (254048 + 419904 * t)) (by omega))
    (iterStep (stepEq (y := (127024 + 209952 * t)) (by omega))
    (iterStep (stepEq (y := (63512 + 104976 * t)) (by omega))
    (iterStep (stepEq (y := (31756 + 52488 * t)) (by omega))
    (iterStep (stepEq (y := (15878 + 26244 * t)) (by omega))
    (iterStep (stepEq (y := (7939 + 13122 * t)) (by omega))
    (iterStep (stepEq (y := (11909 + 19683 * t)) (by omega))
    (rfl))))))))))))))))
  unfold Profile
  rw [show 10 + 144 * (1239 + 2048 * t) = (178426 + 294912 * t) by omega,
      show 89 + 1296 * (1239 + 2048 * t) = (1605833 + 2654208 * t) by omega]
  exact meetLabel hp hl hr

theorem profile_12_2775 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Profile P (2775 + 4096 * t) := by
  have hl : collatzStep^[16] (399610 + 589824 * t) = (40007 + 59049 * t) :=
    (iterStep (stepEq (y := (199805 + 294912 * t)) (by omega))
    (iterStep (stepEq (y := (299708 + 442368 * t)) (by omega))
    (iterStep (stepEq (y := (149854 + 221184 * t)) (by omega))
    (iterStep (stepEq (y := (74927 + 110592 * t)) (by omega))
    (iterStep (stepEq (y := (112391 + 165888 * t)) (by omega))
    (iterStep (stepEq (y := (168587 + 248832 * t)) (by omega))
    (iterStep (stepEq (y := (252881 + 373248 * t)) (by omega))
    (iterStep (stepEq (y := (379322 + 559872 * t)) (by omega))
    (iterStep (stepEq (y := (189661 + 279936 * t)) (by omega))
    (iterStep (stepEq (y := (284492 + 419904 * t)) (by omega))
    (iterStep (stepEq (y := (142246 + 209952 * t)) (by omega))
    (iterStep (stepEq (y := (71123 + 104976 * t)) (by omega))
    (iterStep (stepEq (y := (106685 + 157464 * t)) (by omega))
    (iterStep (stepEq (y := (160028 + 236196 * t)) (by omega))
    (iterStep (stepEq (y := (80014 + 118098 * t)) (by omega))
    (iterStep (stepEq (y := (40007 + 59049 * t)) (by omega))
    (rfl)))))))))))))))))
  have hr : collatzStep^[16] (3596489 + 5308416 * t) = (40007 + 59049 * t) :=
    (iterStep (stepEq (y := (5394734 + 7962624 * t)) (by omega))
    (iterStep (stepEq (y := (2697367 + 3981312 * t)) (by omega))
    (iterStep (stepEq (y := (4046051 + 5971968 * t)) (by omega))
    (iterStep (stepEq (y := (6069077 + 8957952 * t)) (by omega))
    (iterStep (stepEq (y := (9103616 + 13436928 * t)) (by omega))
    (iterStep (stepEq (y := (4551808 + 6718464 * t)) (by omega))
    (iterStep (stepEq (y := (2275904 + 3359232 * t)) (by omega))
    (iterStep (stepEq (y := (1137952 + 1679616 * t)) (by omega))
    (iterStep (stepEq (y := (568976 + 839808 * t)) (by omega))
    (iterStep (stepEq (y := (284488 + 419904 * t)) (by omega))
    (iterStep (stepEq (y := (142244 + 209952 * t)) (by omega))
    (iterStep (stepEq (y := (71122 + 104976 * t)) (by omega))
    (iterStep (stepEq (y := (35561 + 52488 * t)) (by omega))
    (iterStep (stepEq (y := (53342 + 78732 * t)) (by omega))
    (iterStep (stepEq (y := (26671 + 39366 * t)) (by omega))
    (iterStep (stepEq (y := (40007 + 59049 * t)) (by omega))
    (rfl)))))))))))))))))
  unfold Profile
  rw [show 10 + 144 * (2775 + 4096 * t) = (399610 + 589824 * t) by omega,
      show 89 + 1296 * (2775 + 4096 * t) = (3596489 + 5308416 * t) by omega]
  exact meetLabel hp hl hr

theorem profile_13_1076 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Profile P (1076 + 8192 * t) := by
  have hl : collatzStep^[17] (154954 + 1179648 * t) = (7757 + 59049 * t) :=
    (iterStep (stepEq (y := (77477 + 589824 * t)) (by omega))
    (iterStep (stepEq (y := (116216 + 884736 * t)) (by omega))
    (iterStep (stepEq (y := (58108 + 442368 * t)) (by omega))
    (iterStep (stepEq (y := (29054 + 221184 * t)) (by omega))
    (iterStep (stepEq (y := (14527 + 110592 * t)) (by omega))
    (iterStep (stepEq (y := (21791 + 165888 * t)) (by omega))
    (iterStep (stepEq (y := (32687 + 248832 * t)) (by omega))
    (iterStep (stepEq (y := (49031 + 373248 * t)) (by omega))
    (iterStep (stepEq (y := (73547 + 559872 * t)) (by omega))
    (iterStep (stepEq (y := (110321 + 839808 * t)) (by omega))
    (iterStep (stepEq (y := (165482 + 1259712 * t)) (by omega))
    (iterStep (stepEq (y := (82741 + 629856 * t)) (by omega))
    (iterStep (stepEq (y := (124112 + 944784 * t)) (by omega))
    (iterStep (stepEq (y := (62056 + 472392 * t)) (by omega))
    (iterStep (stepEq (y := (31028 + 236196 * t)) (by omega))
    (iterStep (stepEq (y := (15514 + 118098 * t)) (by omega))
    (iterStep (stepEq (y := (7757 + 59049 * t)) (by omega))
    (rfl))))))))))))))))))
  have hr : collatzStep^[17] (1394585 + 10616832 * t) = (7757 + 59049 * t) :=
    (iterStep (stepEq (y := (2091878 + 15925248 * t)) (by omega))
    (iterStep (stepEq (y := (1045939 + 7962624 * t)) (by omega))
    (iterStep (stepEq (y := (1568909 + 11943936 * t)) (by omega))
    (iterStep (stepEq (y := (2353364 + 17915904 * t)) (by omega))
    (iterStep (stepEq (y := (1176682 + 8957952 * t)) (by omega))
    (iterStep (stepEq (y := (588341 + 4478976 * t)) (by omega))
    (iterStep (stepEq (y := (882512 + 6718464 * t)) (by omega))
    (iterStep (stepEq (y := (441256 + 3359232 * t)) (by omega))
    (iterStep (stepEq (y := (220628 + 1679616 * t)) (by omega))
    (iterStep (stepEq (y := (110314 + 839808 * t)) (by omega))
    (iterStep (stepEq (y := (55157 + 419904 * t)) (by omega))
    (iterStep (stepEq (y := (82736 + 629856 * t)) (by omega))
    (iterStep (stepEq (y := (41368 + 314928 * t)) (by omega))
    (iterStep (stepEq (y := (20684 + 157464 * t)) (by omega))
    (iterStep (stepEq (y := (10342 + 78732 * t)) (by omega))
    (iterStep (stepEq (y := (5171 + 39366 * t)) (by omega))
    (iterStep (stepEq (y := (7757 + 59049 * t)) (by omega))
    (rfl))))))))))))))))))
  unfold Profile
  rw [show 10 + 144 * (1076 + 8192 * t) = (154954 + 1179648 * t) by omega,
      show 89 + 1296 * (1076 + 8192 * t) = (1394585 + 10616832 * t) by omega]
  exact meetLabel hp hl hr

theorem profile_13_3799 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Profile P (3799 + 8192 * t) := by
  have hl : collatzStep^[17] (547066 + 1179648 * t) = (82154 + 177147 * t) :=
    (iterStep (stepEq (y := (273533 + 589824 * t)) (by omega))
    (iterStep (stepEq (y := (410300 + 884736 * t)) (by omega))
    (iterStep (stepEq (y := (205150 + 442368 * t)) (by omega))
    (iterStep (stepEq (y := (102575 + 221184 * t)) (by omega))
    (iterStep (stepEq (y := (153863 + 331776 * t)) (by omega))
    (iterStep (stepEq (y := (230795 + 497664 * t)) (by omega))
    (iterStep (stepEq (y := (346193 + 746496 * t)) (by omega))
    (iterStep (stepEq (y := (519290 + 1119744 * t)) (by omega))
    (iterStep (stepEq (y := (259645 + 559872 * t)) (by omega))
    (iterStep (stepEq (y := (389468 + 839808 * t)) (by omega))
    (iterStep (stepEq (y := (194734 + 419904 * t)) (by omega))
    (iterStep (stepEq (y := (97367 + 209952 * t)) (by omega))
    (iterStep (stepEq (y := (146051 + 314928 * t)) (by omega))
    (iterStep (stepEq (y := (219077 + 472392 * t)) (by omega))
    (iterStep (stepEq (y := (328616 + 708588 * t)) (by omega))
    (iterStep (stepEq (y := (164308 + 354294 * t)) (by omega))
    (iterStep (stepEq (y := (82154 + 177147 * t)) (by omega))
    (rfl))))))))))))))))))
  have hr : collatzStep^[17] (4923593 + 10616832 * t) = (82154 + 177147 * t) :=
    (iterStep (stepEq (y := (7385390 + 15925248 * t)) (by omega))
    (iterStep (stepEq (y := (3692695 + 7962624 * t)) (by omega))
    (iterStep (stepEq (y := (5539043 + 11943936 * t)) (by omega))
    (iterStep (stepEq (y := (8308565 + 17915904 * t)) (by omega))
    (iterStep (stepEq (y := (12462848 + 26873856 * t)) (by omega))
    (iterStep (stepEq (y := (6231424 + 13436928 * t)) (by omega))
    (iterStep (stepEq (y := (3115712 + 6718464 * t)) (by omega))
    (iterStep (stepEq (y := (1557856 + 3359232 * t)) (by omega))
    (iterStep (stepEq (y := (778928 + 1679616 * t)) (by omega))
    (iterStep (stepEq (y := (389464 + 839808 * t)) (by omega))
    (iterStep (stepEq (y := (194732 + 419904 * t)) (by omega))
    (iterStep (stepEq (y := (97366 + 209952 * t)) (by omega))
    (iterStep (stepEq (y := (48683 + 104976 * t)) (by omega))
    (iterStep (stepEq (y := (73025 + 157464 * t)) (by omega))
    (iterStep (stepEq (y := (109538 + 236196 * t)) (by omega))
    (iterStep (stepEq (y := (54769 + 118098 * t)) (by omega))
    (iterStep (stepEq (y := (82154 + 177147 * t)) (by omega))
    (rfl))))))))))))))))))
  unfold Profile
  rw [show 10 + 144 * (3799 + 8192 * t) = (547066 + 1179648 * t) by omega,
      show 89 + 1296 * (3799 + 8192 * t) = (4923593 + 10616832 * t) by omega]
  exact meetLabel hp hl hr

theorem profile_13_7639 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Profile P (7639 + 8192 * t) := by
  have hl : collatzStep^[17] (1100026 + 1179648 * t) = (55064 + 59049 * t) :=
    (iterStep (stepEq (y := (550013 + 589824 * t)) (by omega))
    (iterStep (stepEq (y := (825020 + 884736 * t)) (by omega))
    (iterStep (stepEq (y := (412510 + 442368 * t)) (by omega))
    (iterStep (stepEq (y := (206255 + 221184 * t)) (by omega))
    (iterStep (stepEq (y := (309383 + 331776 * t)) (by omega))
    (iterStep (stepEq (y := (464075 + 497664 * t)) (by omega))
    (iterStep (stepEq (y := (696113 + 746496 * t)) (by omega))
    (iterStep (stepEq (y := (1044170 + 1119744 * t)) (by omega))
    (iterStep (stepEq (y := (522085 + 559872 * t)) (by omega))
    (iterStep (stepEq (y := (783128 + 839808 * t)) (by omega))
    (iterStep (stepEq (y := (391564 + 419904 * t)) (by omega))
    (iterStep (stepEq (y := (195782 + 209952 * t)) (by omega))
    (iterStep (stepEq (y := (97891 + 104976 * t)) (by omega))
    (iterStep (stepEq (y := (146837 + 157464 * t)) (by omega))
    (iterStep (stepEq (y := (220256 + 236196 * t)) (by omega))
    (iterStep (stepEq (y := (110128 + 118098 * t)) (by omega))
    (iterStep (stepEq (y := (55064 + 59049 * t)) (by omega))
    (rfl))))))))))))))))))
  have hr : collatzStep^[17] (9900233 + 10616832 * t) = (55064 + 59049 * t) :=
    (iterStep (stepEq (y := (14850350 + 15925248 * t)) (by omega))
    (iterStep (stepEq (y := (7425175 + 7962624 * t)) (by omega))
    (iterStep (stepEq (y := (11137763 + 11943936 * t)) (by omega))
    (iterStep (stepEq (y := (16706645 + 17915904 * t)) (by omega))
    (iterStep (stepEq (y := (25059968 + 26873856 * t)) (by omega))
    (iterStep (stepEq (y := (12529984 + 13436928 * t)) (by omega))
    (iterStep (stepEq (y := (6264992 + 6718464 * t)) (by omega))
    (iterStep (stepEq (y := (3132496 + 3359232 * t)) (by omega))
    (iterStep (stepEq (y := (1566248 + 1679616 * t)) (by omega))
    (iterStep (stepEq (y := (783124 + 839808 * t)) (by omega))
    (iterStep (stepEq (y := (391562 + 419904 * t)) (by omega))
    (iterStep (stepEq (y := (195781 + 209952 * t)) (by omega))
    (iterStep (stepEq (y := (293672 + 314928 * t)) (by omega))
    (iterStep (stepEq (y := (146836 + 157464 * t)) (by omega))
    (iterStep (stepEq (y := (73418 + 78732 * t)) (by omega))
    (iterStep (stepEq (y := (36709 + 39366 * t)) (by omega))
    (iterStep (stepEq (y := (55064 + 59049 * t)) (by omega))
    (rfl))))))))))))))))))
  unfold Profile
  rw [show 10 + 144 * (7639 + 8192 * t) = (1100026 + 1179648 * t) by omega,
      show 89 + 1296 * (7639 + 8192 * t) = (9900233 + 10616832 * t) by omega]
  exact meetLabel hp hl hr

theorem profile_14_343 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Profile P (343 + 16384 * t) := by
  have hl : collatzStep^[18] (49402 + 2359296 * t) = (3710 + 177147 * t) :=
    (iterStep (stepEq (y := (24701 + 1179648 * t)) (by omega))
    (iterStep (stepEq (y := (37052 + 1769472 * t)) (by omega))
    (iterStep (stepEq (y := (18526 + 884736 * t)) (by omega))
    (iterStep (stepEq (y := (9263 + 442368 * t)) (by omega))
    (iterStep (stepEq (y := (13895 + 663552 * t)) (by omega))
    (iterStep (stepEq (y := (20843 + 995328 * t)) (by omega))
    (iterStep (stepEq (y := (31265 + 1492992 * t)) (by omega))
    (iterStep (stepEq (y := (46898 + 2239488 * t)) (by omega))
    (iterStep (stepEq (y := (23449 + 1119744 * t)) (by omega))
    (iterStep (stepEq (y := (35174 + 1679616 * t)) (by omega))
    (iterStep (stepEq (y := (17587 + 839808 * t)) (by omega))
    (iterStep (stepEq (y := (26381 + 1259712 * t)) (by omega))
    (iterStep (stepEq (y := (39572 + 1889568 * t)) (by omega))
    (iterStep (stepEq (y := (19786 + 944784 * t)) (by omega))
    (iterStep (stepEq (y := (9893 + 472392 * t)) (by omega))
    (iterStep (stepEq (y := (14840 + 708588 * t)) (by omega))
    (iterStep (stepEq (y := (7420 + 354294 * t)) (by omega))
    (iterStep (stepEq (y := (3710 + 177147 * t)) (by omega))
    (rfl)))))))))))))))))))
  have hr : collatzStep^[18] (444617 + 21233664 * t) = (3710 + 177147 * t) :=
    (iterStep (stepEq (y := (666926 + 31850496 * t)) (by omega))
    (iterStep (stepEq (y := (333463 + 15925248 * t)) (by omega))
    (iterStep (stepEq (y := (500195 + 23887872 * t)) (by omega))
    (iterStep (stepEq (y := (750293 + 35831808 * t)) (by omega))
    (iterStep (stepEq (y := (1125440 + 53747712 * t)) (by omega))
    (iterStep (stepEq (y := (562720 + 26873856 * t)) (by omega))
    (iterStep (stepEq (y := (281360 + 13436928 * t)) (by omega))
    (iterStep (stepEq (y := (140680 + 6718464 * t)) (by omega))
    (iterStep (stepEq (y := (70340 + 3359232 * t)) (by omega))
    (iterStep (stepEq (y := (35170 + 1679616 * t)) (by omega))
    (iterStep (stepEq (y := (17585 + 839808 * t)) (by omega))
    (iterStep (stepEq (y := (26378 + 1259712 * t)) (by omega))
    (iterStep (stepEq (y := (13189 + 629856 * t)) (by omega))
    (iterStep (stepEq (y := (19784 + 944784 * t)) (by omega))
    (iterStep (stepEq (y := (9892 + 472392 * t)) (by omega))
    (iterStep (stepEq (y := (4946 + 236196 * t)) (by omega))
    (iterStep (stepEq (y := (2473 + 118098 * t)) (by omega))
    (iterStep (stepEq (y := (3710 + 177147 * t)) (by omega))
    (rfl)))))))))))))))))))
  unfold Profile
  rw [show 10 + 144 * (343 + 16384 * t) = (49402 + 2359296 * t) by omega,
      show 89 + 1296 * (343 + 16384 * t) = (444617 + 21233664 * t) by omega]
  exact meetLabel hp hl hr

theorem profile_14_1495 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Profile P (1495 + 16384 * t) := by
  have hl : collatzStep^[18] (215290 + 2359296 * t) = (16166 + 177147 * t) :=
    (iterStep (stepEq (y := (107645 + 1179648 * t)) (by omega))
    (iterStep (stepEq (y := (161468 + 1769472 * t)) (by omega))
    (iterStep (stepEq (y := (80734 + 884736 * t)) (by omega))
    (iterStep (stepEq (y := (40367 + 442368 * t)) (by omega))
    (iterStep (stepEq (y := (60551 + 663552 * t)) (by omega))
    (iterStep (stepEq (y := (90827 + 995328 * t)) (by omega))
    (iterStep (stepEq (y := (136241 + 1492992 * t)) (by omega))
    (iterStep (stepEq (y := (204362 + 2239488 * t)) (by omega))
    (iterStep (stepEq (y := (102181 + 1119744 * t)) (by omega))
    (iterStep (stepEq (y := (153272 + 1679616 * t)) (by omega))
    (iterStep (stepEq (y := (76636 + 839808 * t)) (by omega))
    (iterStep (stepEq (y := (38318 + 419904 * t)) (by omega))
    (iterStep (stepEq (y := (19159 + 209952 * t)) (by omega))
    (iterStep (stepEq (y := (28739 + 314928 * t)) (by omega))
    (iterStep (stepEq (y := (43109 + 472392 * t)) (by omega))
    (iterStep (stepEq (y := (64664 + 708588 * t)) (by omega))
    (iterStep (stepEq (y := (32332 + 354294 * t)) (by omega))
    (iterStep (stepEq (y := (16166 + 177147 * t)) (by omega))
    (rfl)))))))))))))))))))
  have hr : collatzStep^[18] (1937609 + 21233664 * t) = (16166 + 177147 * t) :=
    (iterStep (stepEq (y := (2906414 + 31850496 * t)) (by omega))
    (iterStep (stepEq (y := (1453207 + 15925248 * t)) (by omega))
    (iterStep (stepEq (y := (2179811 + 23887872 * t)) (by omega))
    (iterStep (stepEq (y := (3269717 + 35831808 * t)) (by omega))
    (iterStep (stepEq (y := (4904576 + 53747712 * t)) (by omega))
    (iterStep (stepEq (y := (2452288 + 26873856 * t)) (by omega))
    (iterStep (stepEq (y := (1226144 + 13436928 * t)) (by omega))
    (iterStep (stepEq (y := (613072 + 6718464 * t)) (by omega))
    (iterStep (stepEq (y := (306536 + 3359232 * t)) (by omega))
    (iterStep (stepEq (y := (153268 + 1679616 * t)) (by omega))
    (iterStep (stepEq (y := (76634 + 839808 * t)) (by omega))
    (iterStep (stepEq (y := (38317 + 419904 * t)) (by omega))
    (iterStep (stepEq (y := (57476 + 629856 * t)) (by omega))
    (iterStep (stepEq (y := (28738 + 314928 * t)) (by omega))
    (iterStep (stepEq (y := (14369 + 157464 * t)) (by omega))
    (iterStep (stepEq (y := (21554 + 236196 * t)) (by omega))
    (iterStep (stepEq (y := (10777 + 118098 * t)) (by omega))
    (iterStep (stepEq (y := (16166 + 177147 * t)) (by omega))
    (rfl)))))))))))))))))))
  unfold Profile
  rw [show 10 + 144 * (1495 + 16384 * t) = (215290 + 2359296 * t) by omega,
      show 89 + 1296 * (1495 + 16384 * t) = (1937609 + 21233664 * t) by omega]
  exact meetLabel hp hl hr

theorem profile_14_1751 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Profile P (1751 + 16384 * t) := by
  have hl : collatzStep^[18] (252154 + 2359296 * t) = (56801 + 531441 * t) :=
    (iterStep (stepEq (y := (126077 + 1179648 * t)) (by omega))
    (iterStep (stepEq (y := (189116 + 1769472 * t)) (by omega))
    (iterStep (stepEq (y := (94558 + 884736 * t)) (by omega))
    (iterStep (stepEq (y := (47279 + 442368 * t)) (by omega))
    (iterStep (stepEq (y := (70919 + 663552 * t)) (by omega))
    (iterStep (stepEq (y := (106379 + 995328 * t)) (by omega))
    (iterStep (stepEq (y := (159569 + 1492992 * t)) (by omega))
    (iterStep (stepEq (y := (239354 + 2239488 * t)) (by omega))
    (iterStep (stepEq (y := (119677 + 1119744 * t)) (by omega))
    (iterStep (stepEq (y := (179516 + 1679616 * t)) (by omega))
    (iterStep (stepEq (y := (89758 + 839808 * t)) (by omega))
    (iterStep (stepEq (y := (44879 + 419904 * t)) (by omega))
    (iterStep (stepEq (y := (67319 + 629856 * t)) (by omega))
    (iterStep (stepEq (y := (100979 + 944784 * t)) (by omega))
    (iterStep (stepEq (y := (151469 + 1417176 * t)) (by omega))
    (iterStep (stepEq (y := (227204 + 2125764 * t)) (by omega))
    (iterStep (stepEq (y := (113602 + 1062882 * t)) (by omega))
    (iterStep (stepEq (y := (56801 + 531441 * t)) (by omega))
    (rfl)))))))))))))))))))
  have hr : collatzStep^[18] (2269385 + 21233664 * t) = (56801 + 531441 * t) :=
    (iterStep (stepEq (y := (3404078 + 31850496 * t)) (by omega))
    (iterStep (stepEq (y := (1702039 + 15925248 * t)) (by omega))
    (iterStep (stepEq (y := (2553059 + 23887872 * t)) (by omega))
    (iterStep (stepEq (y := (3829589 + 35831808 * t)) (by omega))
    (iterStep (stepEq (y := (5744384 + 53747712 * t)) (by omega))
    (iterStep (stepEq (y := (2872192 + 26873856 * t)) (by omega))
    (iterStep (stepEq (y := (1436096 + 13436928 * t)) (by omega))
    (iterStep (stepEq (y := (718048 + 6718464 * t)) (by omega))
    (iterStep (stepEq (y := (359024 + 3359232 * t)) (by omega))
    (iterStep (stepEq (y := (179512 + 1679616 * t)) (by omega))
    (iterStep (stepEq (y := (89756 + 839808 * t)) (by omega))
    (iterStep (stepEq (y := (44878 + 419904 * t)) (by omega))
    (iterStep (stepEq (y := (22439 + 209952 * t)) (by omega))
    (iterStep (stepEq (y := (33659 + 314928 * t)) (by omega))
    (iterStep (stepEq (y := (50489 + 472392 * t)) (by omega))
    (iterStep (stepEq (y := (75734 + 708588 * t)) (by omega))
    (iterStep (stepEq (y := (37867 + 354294 * t)) (by omega))
    (iterStep (stepEq (y := (56801 + 531441 * t)) (by omega))
    (rfl)))))))))))))))))))
  unfold Profile
  rw [show 10 + 144 * (1751 + 16384 * t) = (252154 + 2359296 * t) by omega,
      show 89 + 1296 * (1751 + 16384 * t) = (2269385 + 21233664 * t) by omega]
  exact meetLabel hp hl hr

theorem profile_14_2740 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Profile P (2740 + 16384 * t) := by
  have hl : collatzStep^[18] (394570 + 2359296 * t) = (29627 + 177147 * t) :=
    (iterStep (stepEq (y := (197285 + 1179648 * t)) (by omega))
    (iterStep (stepEq (y := (295928 + 1769472 * t)) (by omega))
    (iterStep (stepEq (y := (147964 + 884736 * t)) (by omega))
    (iterStep (stepEq (y := (73982 + 442368 * t)) (by omega))
    (iterStep (stepEq (y := (36991 + 221184 * t)) (by omega))
    (iterStep (stepEq (y := (55487 + 331776 * t)) (by omega))
    (iterStep (stepEq (y := (83231 + 497664 * t)) (by omega))
    (iterStep (stepEq (y := (124847 + 746496 * t)) (by omega))
    (iterStep (stepEq (y := (187271 + 1119744 * t)) (by omega))
    (iterStep (stepEq (y := (280907 + 1679616 * t)) (by omega))
    (iterStep (stepEq (y := (421361 + 2519424 * t)) (by omega))
    (iterStep (stepEq (y := (632042 + 3779136 * t)) (by omega))
    (iterStep (stepEq (y := (316021 + 1889568 * t)) (by omega))
    (iterStep (stepEq (y := (474032 + 2834352 * t)) (by omega))
    (iterStep (stepEq (y := (237016 + 1417176 * t)) (by omega))
    (iterStep (stepEq (y := (118508 + 708588 * t)) (by omega))
    (iterStep (stepEq (y := (59254 + 354294 * t)) (by omega))
    (iterStep (stepEq (y := (29627 + 177147 * t)) (by omega))
    (rfl)))))))))))))))))))
  have hr : collatzStep^[18] (3551129 + 21233664 * t) = (29627 + 177147 * t) :=
    (iterStep (stepEq (y := (5326694 + 31850496 * t)) (by omega))
    (iterStep (stepEq (y := (2663347 + 15925248 * t)) (by omega))
    (iterStep (stepEq (y := (3995021 + 23887872 * t)) (by omega))
    (iterStep (stepEq (y := (5992532 + 35831808 * t)) (by omega))
    (iterStep (stepEq (y := (2996266 + 17915904 * t)) (by omega))
    (iterStep (stepEq (y := (1498133 + 8957952 * t)) (by omega))
    (iterStep (stepEq (y := (2247200 + 13436928 * t)) (by omega))
    (iterStep (stepEq (y := (1123600 + 6718464 * t)) (by omega))
    (iterStep (stepEq (y := (561800 + 3359232 * t)) (by omega))
    (iterStep (stepEq (y := (280900 + 1679616 * t)) (by omega))
    (iterStep (stepEq (y := (140450 + 839808 * t)) (by omega))
    (iterStep (stepEq (y := (70225 + 419904 * t)) (by omega))
    (iterStep (stepEq (y := (105338 + 629856 * t)) (by omega))
    (iterStep (stepEq (y := (52669 + 314928 * t)) (by omega))
    (iterStep (stepEq (y := (79004 + 472392 * t)) (by omega))
    (iterStep (stepEq (y := (39502 + 236196 * t)) (by omega))
    (iterStep (stepEq (y := (19751 + 118098 * t)) (by omega))
    (iterStep (stepEq (y := (29627 + 177147 * t)) (by omega))
    (rfl)))))))))))))))))))
  unfold Profile
  rw [show 10 + 144 * (2740 + 16384 * t) = (394570 + 2359296 * t) by omega,
      show 89 + 1296 * (2740 + 16384 * t) = (3551129 + 21233664 * t) by omega]
  exact meetLabel hp hl hr

theorem profile_14_3124 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Profile P (3124 + 16384 * t) := by
  have hl : collatzStep^[18] (449866 + 2359296 * t) = (33779 + 177147 * t) :=
    (iterStep (stepEq (y := (224933 + 1179648 * t)) (by omega))
    (iterStep (stepEq (y := (337400 + 1769472 * t)) (by omega))
    (iterStep (stepEq (y := (168700 + 884736 * t)) (by omega))
    (iterStep (stepEq (y := (84350 + 442368 * t)) (by omega))
    (iterStep (stepEq (y := (42175 + 221184 * t)) (by omega))
    (iterStep (stepEq (y := (63263 + 331776 * t)) (by omega))
    (iterStep (stepEq (y := (94895 + 497664 * t)) (by omega))
    (iterStep (stepEq (y := (142343 + 746496 * t)) (by omega))
    (iterStep (stepEq (y := (213515 + 1119744 * t)) (by omega))
    (iterStep (stepEq (y := (320273 + 1679616 * t)) (by omega))
    (iterStep (stepEq (y := (480410 + 2519424 * t)) (by omega))
    (iterStep (stepEq (y := (240205 + 1259712 * t)) (by omega))
    (iterStep (stepEq (y := (360308 + 1889568 * t)) (by omega))
    (iterStep (stepEq (y := (180154 + 944784 * t)) (by omega))
    (iterStep (stepEq (y := (90077 + 472392 * t)) (by omega))
    (iterStep (stepEq (y := (135116 + 708588 * t)) (by omega))
    (iterStep (stepEq (y := (67558 + 354294 * t)) (by omega))
    (iterStep (stepEq (y := (33779 + 177147 * t)) (by omega))
    (rfl)))))))))))))))))))
  have hr : collatzStep^[18] (4048793 + 21233664 * t) = (33779 + 177147 * t) :=
    (iterStep (stepEq (y := (6073190 + 31850496 * t)) (by omega))
    (iterStep (stepEq (y := (3036595 + 15925248 * t)) (by omega))
    (iterStep (stepEq (y := (4554893 + 23887872 * t)) (by omega))
    (iterStep (stepEq (y := (6832340 + 35831808 * t)) (by omega))
    (iterStep (stepEq (y := (3416170 + 17915904 * t)) (by omega))
    (iterStep (stepEq (y := (1708085 + 8957952 * t)) (by omega))
    (iterStep (stepEq (y := (2562128 + 13436928 * t)) (by omega))
    (iterStep (stepEq (y := (1281064 + 6718464 * t)) (by omega))
    (iterStep (stepEq (y := (640532 + 3359232 * t)) (by omega))
    (iterStep (stepEq (y := (320266 + 1679616 * t)) (by omega))
    (iterStep (stepEq (y := (160133 + 839808 * t)) (by omega))
    (iterStep (stepEq (y := (240200 + 1259712 * t)) (by omega))
    (iterStep (stepEq (y := (120100 + 629856 * t)) (by omega))
    (iterStep (stepEq (y := (60050 + 314928 * t)) (by omega))
    (iterStep (stepEq (y := (30025 + 157464 * t)) (by omega))
    (iterStep (stepEq (y := (45038 + 236196 * t)) (by omega))
    (iterStep (stepEq (y := (22519 + 118098 * t)) (by omega))
    (iterStep (stepEq (y := (33779 + 177147 * t)) (by omega))
    (rfl)))))))))))))))))))
  unfold Profile
  rw [show 10 + 144 * (3124 + 16384 * t) = (449866 + 2359296 * t) by omega,
      show 89 + 1296 * (3124 + 16384 * t) = (4048793 + 21233664 * t) by omega]
  exact meetLabel hp hl hr

theorem profile_14_6695 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Profile P (6695 + 16384 * t) := by
  have hl : collatzStep^[18] (964090 + 2359296 * t) = (72389 + 177147 * t) :=
    (iterStep (stepEq (y := (482045 + 1179648 * t)) (by omega))
    (iterStep (stepEq (y := (723068 + 1769472 * t)) (by omega))
    (iterStep (stepEq (y := (361534 + 884736 * t)) (by omega))
    (iterStep (stepEq (y := (180767 + 442368 * t)) (by omega))
    (iterStep (stepEq (y := (271151 + 663552 * t)) (by omega))
    (iterStep (stepEq (y := (406727 + 995328 * t)) (by omega))
    (iterStep (stepEq (y := (610091 + 1492992 * t)) (by omega))
    (iterStep (stepEq (y := (915137 + 2239488 * t)) (by omega))
    (iterStep (stepEq (y := (1372706 + 3359232 * t)) (by omega))
    (iterStep (stepEq (y := (686353 + 1679616 * t)) (by omega))
    (iterStep (stepEq (y := (1029530 + 2519424 * t)) (by omega))
    (iterStep (stepEq (y := (514765 + 1259712 * t)) (by omega))
    (iterStep (stepEq (y := (772148 + 1889568 * t)) (by omega))
    (iterStep (stepEq (y := (386074 + 944784 * t)) (by omega))
    (iterStep (stepEq (y := (193037 + 472392 * t)) (by omega))
    (iterStep (stepEq (y := (289556 + 708588 * t)) (by omega))
    (iterStep (stepEq (y := (144778 + 354294 * t)) (by omega))
    (iterStep (stepEq (y := (72389 + 177147 * t)) (by omega))
    (rfl)))))))))))))))))))
  have hr : collatzStep^[18] (8676809 + 21233664 * t) = (72389 + 177147 * t) :=
    (iterStep (stepEq (y := (13015214 + 31850496 * t)) (by omega))
    (iterStep (stepEq (y := (6507607 + 15925248 * t)) (by omega))
    (iterStep (stepEq (y := (9761411 + 23887872 * t)) (by omega))
    (iterStep (stepEq (y := (14642117 + 35831808 * t)) (by omega))
    (iterStep (stepEq (y := (21963176 + 53747712 * t)) (by omega))
    (iterStep (stepEq (y := (10981588 + 26873856 * t)) (by omega))
    (iterStep (stepEq (y := (5490794 + 13436928 * t)) (by omega))
    (iterStep (stepEq (y := (2745397 + 6718464 * t)) (by omega))
    (iterStep (stepEq (y := (4118096 + 10077696 * t)) (by omega))
    (iterStep (stepEq (y := (2059048 + 5038848 * t)) (by omega))
    (iterStep (stepEq (y := (1029524 + 2519424 * t)) (by omega))
    (iterStep (stepEq (y := (514762 + 1259712 * t)) (by omega))
    (iterStep (stepEq (y := (257381 + 629856 * t)) (by omega))
    (iterStep (stepEq (y := (386072 + 944784 * t)) (by omega))
    (iterStep (stepEq (y := (193036 + 472392 * t)) (by omega))
    (iterStep (stepEq (y := (96518 + 236196 * t)) (by omega))
    (iterStep (stepEq (y := (48259 + 118098 * t)) (by omega))
    (iterStep (stepEq (y := (72389 + 177147 * t)) (by omega))
    (rfl)))))))))))))))))))
  unfold Profile
  rw [show 10 + 144 * (6695 + 16384 * t) = (964090 + 2359296 * t) by omega,
      show 89 + 1296 * (6695 + 16384 * t) = (8676809 + 21233664 * t) by omega]
  exact meetLabel hp hl hr

theorem profile_14_9016 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Profile P (9016 + 16384 * t) := by
  have hl : collatzStep^[18] (1298314 + 2359296 * t) = (3611 + 6561 * t) :=
    (iterStep (stepEq (y := (649157 + 1179648 * t)) (by omega))
    (iterStep (stepEq (y := (973736 + 1769472 * t)) (by omega))
    (iterStep (stepEq (y := (486868 + 884736 * t)) (by omega))
    (iterStep (stepEq (y := (243434 + 442368 * t)) (by omega))
    (iterStep (stepEq (y := (121717 + 221184 * t)) (by omega))
    (iterStep (stepEq (y := (182576 + 331776 * t)) (by omega))
    (iterStep (stepEq (y := (91288 + 165888 * t)) (by omega))
    (iterStep (stepEq (y := (45644 + 82944 * t)) (by omega))
    (iterStep (stepEq (y := (22822 + 41472 * t)) (by omega))
    (iterStep (stepEq (y := (11411 + 20736 * t)) (by omega))
    (iterStep (stepEq (y := (17117 + 31104 * t)) (by omega))
    (iterStep (stepEq (y := (25676 + 46656 * t)) (by omega))
    (iterStep (stepEq (y := (12838 + 23328 * t)) (by omega))
    (iterStep (stepEq (y := (6419 + 11664 * t)) (by omega))
    (iterStep (stepEq (y := (9629 + 17496 * t)) (by omega))
    (iterStep (stepEq (y := (14444 + 26244 * t)) (by omega))
    (iterStep (stepEq (y := (7222 + 13122 * t)) (by omega))
    (iterStep (stepEq (y := (3611 + 6561 * t)) (by omega))
    (rfl)))))))))))))))))))
  have hr : collatzStep^[18] (11684825 + 21233664 * t) = (3611 + 6561 * t) :=
    (iterStep (stepEq (y := (17527238 + 31850496 * t)) (by omega))
    (iterStep (stepEq (y := (8763619 + 15925248 * t)) (by omega))
    (iterStep (stepEq (y := (13145429 + 23887872 * t)) (by omega))
    (iterStep (stepEq (y := (19718144 + 35831808 * t)) (by omega))
    (iterStep (stepEq (y := (9859072 + 17915904 * t)) (by omega))
    (iterStep (stepEq (y := (4929536 + 8957952 * t)) (by omega))
    (iterStep (stepEq (y := (2464768 + 4478976 * t)) (by omega))
    (iterStep (stepEq (y := (1232384 + 2239488 * t)) (by omega))
    (iterStep (stepEq (y := (616192 + 1119744 * t)) (by omega))
    (iterStep (stepEq (y := (308096 + 559872 * t)) (by omega))
    (iterStep (stepEq (y := (154048 + 279936 * t)) (by omega))
    (iterStep (stepEq (y := (77024 + 139968 * t)) (by omega))
    (iterStep (stepEq (y := (38512 + 69984 * t)) (by omega))
    (iterStep (stepEq (y := (19256 + 34992 * t)) (by omega))
    (iterStep (stepEq (y := (9628 + 17496 * t)) (by omega))
    (iterStep (stepEq (y := (4814 + 8748 * t)) (by omega))
    (iterStep (stepEq (y := (2407 + 4374 * t)) (by omega))
    (iterStep (stepEq (y := (3611 + 6561 * t)) (by omega))
    (rfl)))))))))))))))))))
  unfold Profile
  rw [show 10 + 144 * (9016 + 16384 * t) = (1298314 + 2359296 * t) by omega,
      show 89 + 1296 * (9016 + 16384 * t) = (11684825 + 21233664 * t) by omega]
  exact meetLabel hp hl hr

theorem profile_14_13148 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Profile P (13148 + 16384 * t) := by
  have hl : collatzStep^[18] (1893322 + 2359296 * t) = (47387 + 59049 * t) :=
    (iterStep (stepEq (y := (946661 + 1179648 * t)) (by omega))
    (iterStep (stepEq (y := (1419992 + 1769472 * t)) (by omega))
    (iterStep (stepEq (y := (709996 + 884736 * t)) (by omega))
    (iterStep (stepEq (y := (354998 + 442368 * t)) (by omega))
    (iterStep (stepEq (y := (177499 + 221184 * t)) (by omega))
    (iterStep (stepEq (y := (266249 + 331776 * t)) (by omega))
    (iterStep (stepEq (y := (399374 + 497664 * t)) (by omega))
    (iterStep (stepEq (y := (199687 + 248832 * t)) (by omega))
    (iterStep (stepEq (y := (299531 + 373248 * t)) (by omega))
    (iterStep (stepEq (y := (449297 + 559872 * t)) (by omega))
    (iterStep (stepEq (y := (673946 + 839808 * t)) (by omega))
    (iterStep (stepEq (y := (336973 + 419904 * t)) (by omega))
    (iterStep (stepEq (y := (505460 + 629856 * t)) (by omega))
    (iterStep (stepEq (y := (252730 + 314928 * t)) (by omega))
    (iterStep (stepEq (y := (126365 + 157464 * t)) (by omega))
    (iterStep (stepEq (y := (189548 + 236196 * t)) (by omega))
    (iterStep (stepEq (y := (94774 + 118098 * t)) (by omega))
    (iterStep (stepEq (y := (47387 + 59049 * t)) (by omega))
    (rfl)))))))))))))))))))
  have hr : collatzStep^[18] (17039897 + 21233664 * t) = (47387 + 59049 * t) :=
    (iterStep (stepEq (y := (25559846 + 31850496 * t)) (by omega))
    (iterStep (stepEq (y := (12779923 + 15925248 * t)) (by omega))
    (iterStep (stepEq (y := (19169885 + 23887872 * t)) (by omega))
    (iterStep (stepEq (y := (28754828 + 35831808 * t)) (by omega))
    (iterStep (stepEq (y := (14377414 + 17915904 * t)) (by omega))
    (iterStep (stepEq (y := (7188707 + 8957952 * t)) (by omega))
    (iterStep (stepEq (y := (10783061 + 13436928 * t)) (by omega))
    (iterStep (stepEq (y := (16174592 + 20155392 * t)) (by omega))
    (iterStep (stepEq (y := (8087296 + 10077696 * t)) (by omega))
    (iterStep (stepEq (y := (4043648 + 5038848 * t)) (by omega))
    (iterStep (stepEq (y := (2021824 + 2519424 * t)) (by omega))
    (iterStep (stepEq (y := (1010912 + 1259712 * t)) (by omega))
    (iterStep (stepEq (y := (505456 + 629856 * t)) (by omega))
    (iterStep (stepEq (y := (252728 + 314928 * t)) (by omega))
    (iterStep (stepEq (y := (126364 + 157464 * t)) (by omega))
    (iterStep (stepEq (y := (63182 + 78732 * t)) (by omega))
    (iterStep (stepEq (y := (31591 + 39366 * t)) (by omega))
    (iterStep (stepEq (y := (47387 + 59049 * t)) (by omega))
    (rfl)))))))))))))))))))
  unfold Profile
  rw [show 10 + 144 * (13148 + 16384 * t) = (1893322 + 2359296 * t) by omega,
      show 89 + 1296 * (13148 + 16384 * t) = (17039897 + 21233664 * t) by omega]
  exact meetLabel hp hl hr

theorem profile_14_13335 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Profile P (13335 + 16384 * t) := by
  have hl : collatzStep^[18] (1920250 + 2359296 * t) = (144182 + 177147 * t) :=
    (iterStep (stepEq (y := (960125 + 1179648 * t)) (by omega))
    (iterStep (stepEq (y := (1440188 + 1769472 * t)) (by omega))
    (iterStep (stepEq (y := (720094 + 884736 * t)) (by omega))
    (iterStep (stepEq (y := (360047 + 442368 * t)) (by omega))
    (iterStep (stepEq (y := (540071 + 663552 * t)) (by omega))
    (iterStep (stepEq (y := (810107 + 995328 * t)) (by omega))
    (iterStep (stepEq (y := (1215161 + 1492992 * t)) (by omega))
    (iterStep (stepEq (y := (1822742 + 2239488 * t)) (by omega))
    (iterStep (stepEq (y := (911371 + 1119744 * t)) (by omega))
    (iterStep (stepEq (y := (1367057 + 1679616 * t)) (by omega))
    (iterStep (stepEq (y := (2050586 + 2519424 * t)) (by omega))
    (iterStep (stepEq (y := (1025293 + 1259712 * t)) (by omega))
    (iterStep (stepEq (y := (1537940 + 1889568 * t)) (by omega))
    (iterStep (stepEq (y := (768970 + 944784 * t)) (by omega))
    (iterStep (stepEq (y := (384485 + 472392 * t)) (by omega))
    (iterStep (stepEq (y := (576728 + 708588 * t)) (by omega))
    (iterStep (stepEq (y := (288364 + 354294 * t)) (by omega))
    (iterStep (stepEq (y := (144182 + 177147 * t)) (by omega))
    (rfl)))))))))))))))))))
  have hr : collatzStep^[18] (17282249 + 21233664 * t) = (144182 + 177147 * t) :=
    (iterStep (stepEq (y := (25923374 + 31850496 * t)) (by omega))
    (iterStep (stepEq (y := (12961687 + 15925248 * t)) (by omega))
    (iterStep (stepEq (y := (19442531 + 23887872 * t)) (by omega))
    (iterStep (stepEq (y := (29163797 + 35831808 * t)) (by omega))
    (iterStep (stepEq (y := (43745696 + 53747712 * t)) (by omega))
    (iterStep (stepEq (y := (21872848 + 26873856 * t)) (by omega))
    (iterStep (stepEq (y := (10936424 + 13436928 * t)) (by omega))
    (iterStep (stepEq (y := (5468212 + 6718464 * t)) (by omega))
    (iterStep (stepEq (y := (2734106 + 3359232 * t)) (by omega))
    (iterStep (stepEq (y := (1367053 + 1679616 * t)) (by omega))
    (iterStep (stepEq (y := (2050580 + 2519424 * t)) (by omega))
    (iterStep (stepEq (y := (1025290 + 1259712 * t)) (by omega))
    (iterStep (stepEq (y := (512645 + 629856 * t)) (by omega))
    (iterStep (stepEq (y := (768968 + 944784 * t)) (by omega))
    (iterStep (stepEq (y := (384484 + 472392 * t)) (by omega))
    (iterStep (stepEq (y := (192242 + 236196 * t)) (by omega))
    (iterStep (stepEq (y := (96121 + 118098 * t)) (by omega))
    (iterStep (stepEq (y := (144182 + 177147 * t)) (by omega))
    (rfl)))))))))))))))))))
  unfold Profile
  rw [show 10 + 144 * (13335 + 16384 * t) = (1920250 + 2359296 * t) by omega,
      show 89 + 1296 * (13335 + 16384 * t) = (17282249 + 21233664 * t) by omega]
  exact meetLabel hp hl hr

theorem profile_14_14719 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Profile P (14719 + 16384 * t) := by
  have hl : collatzStep^[18] (2119546 + 2359296 * t) = (159146 + 177147 * t) :=
    (iterStep (stepEq (y := (1059773 + 1179648 * t)) (by omega))
    (iterStep (stepEq (y := (1589660 + 1769472 * t)) (by omega))
    (iterStep (stepEq (y := (794830 + 884736 * t)) (by omega))
    (iterStep (stepEq (y := (397415 + 442368 * t)) (by omega))
    (iterStep (stepEq (y := (596123 + 663552 * t)) (by omega))
    (iterStep (stepEq (y := (894185 + 995328 * t)) (by omega))
    (iterStep (stepEq (y := (1341278 + 1492992 * t)) (by omega))
    (iterStep (stepEq (y := (670639 + 746496 * t)) (by omega))
    (iterStep (stepEq (y := (1005959 + 1119744 * t)) (by omega))
    (iterStep (stepEq (y := (1508939 + 1679616 * t)) (by omega))
    (iterStep (stepEq (y := (2263409 + 2519424 * t)) (by omega))
    (iterStep (stepEq (y := (3395114 + 3779136 * t)) (by omega))
    (iterStep (stepEq (y := (1697557 + 1889568 * t)) (by omega))
    (iterStep (stepEq (y := (2546336 + 2834352 * t)) (by omega))
    (iterStep (stepEq (y := (1273168 + 1417176 * t)) (by omega))
    (iterStep (stepEq (y := (636584 + 708588 * t)) (by omega))
    (iterStep (stepEq (y := (318292 + 354294 * t)) (by omega))
    (iterStep (stepEq (y := (159146 + 177147 * t)) (by omega))
    (rfl)))))))))))))))))))
  have hr : collatzStep^[18] (19075913 + 21233664 * t) = (159146 + 177147 * t) :=
    (iterStep (stepEq (y := (28613870 + 31850496 * t)) (by omega))
    (iterStep (stepEq (y := (14306935 + 15925248 * t)) (by omega))
    (iterStep (stepEq (y := (21460403 + 23887872 * t)) (by omega))
    (iterStep (stepEq (y := (32190605 + 35831808 * t)) (by omega))
    (iterStep (stepEq (y := (48285908 + 53747712 * t)) (by omega))
    (iterStep (stepEq (y := (24142954 + 26873856 * t)) (by omega))
    (iterStep (stepEq (y := (12071477 + 13436928 * t)) (by omega))
    (iterStep (stepEq (y := (18107216 + 20155392 * t)) (by omega))
    (iterStep (stepEq (y := (9053608 + 10077696 * t)) (by omega))
    (iterStep (stepEq (y := (4526804 + 5038848 * t)) (by omega))
    (iterStep (stepEq (y := (2263402 + 2519424 * t)) (by omega))
    (iterStep (stepEq (y := (1131701 + 1259712 * t)) (by omega))
    (iterStep (stepEq (y := (1697552 + 1889568 * t)) (by omega))
    (iterStep (stepEq (y := (848776 + 944784 * t)) (by omega))
    (iterStep (stepEq (y := (424388 + 472392 * t)) (by omega))
    (iterStep (stepEq (y := (212194 + 236196 * t)) (by omega))
    (iterStep (stepEq (y := (106097 + 118098 * t)) (by omega))
    (iterStep (stepEq (y := (159146 + 177147 * t)) (by omega))
    (rfl)))))))))))))))))))
  unfold Profile
  rw [show 10 + 144 * (14719 + 16384 * t) = (2119546 + 2359296 * t) by omega,
      show 89 + 1296 * (14719 + 16384 * t) = (19075913 + 21233664 * t) by omega]
  exact meetLabel hp hl hr

theorem profile_14_14896 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Profile P (14896 + 16384 * t) := by
  have hl : collatzStep^[18] (2145034 + 2359296 * t) = (53687 + 59049 * t) :=
    (iterStep (stepEq (y := (1072517 + 1179648 * t)) (by omega))
    (iterStep (stepEq (y := (1608776 + 1769472 * t)) (by omega))
    (iterStep (stepEq (y := (804388 + 884736 * t)) (by omega))
    (iterStep (stepEq (y := (402194 + 442368 * t)) (by omega))
    (iterStep (stepEq (y := (201097 + 221184 * t)) (by omega))
    (iterStep (stepEq (y := (301646 + 331776 * t)) (by omega))
    (iterStep (stepEq (y := (150823 + 165888 * t)) (by omega))
    (iterStep (stepEq (y := (226235 + 248832 * t)) (by omega))
    (iterStep (stepEq (y := (339353 + 373248 * t)) (by omega))
    (iterStep (stepEq (y := (509030 + 559872 * t)) (by omega))
    (iterStep (stepEq (y := (254515 + 279936 * t)) (by omega))
    (iterStep (stepEq (y := (381773 + 419904 * t)) (by omega))
    (iterStep (stepEq (y := (572660 + 629856 * t)) (by omega))
    (iterStep (stepEq (y := (286330 + 314928 * t)) (by omega))
    (iterStep (stepEq (y := (143165 + 157464 * t)) (by omega))
    (iterStep (stepEq (y := (214748 + 236196 * t)) (by omega))
    (iterStep (stepEq (y := (107374 + 118098 * t)) (by omega))
    (iterStep (stepEq (y := (53687 + 59049 * t)) (by omega))
    (rfl)))))))))))))))))))
  have hr : collatzStep^[18] (19305305 + 21233664 * t) = (53687 + 59049 * t) :=
    (iterStep (stepEq (y := (28957958 + 31850496 * t)) (by omega))
    (iterStep (stepEq (y := (14478979 + 15925248 * t)) (by omega))
    (iterStep (stepEq (y := (21718469 + 23887872 * t)) (by omega))
    (iterStep (stepEq (y := (32577704 + 35831808 * t)) (by omega))
    (iterStep (stepEq (y := (16288852 + 17915904 * t)) (by omega))
    (iterStep (stepEq (y := (8144426 + 8957952 * t)) (by omega))
    (iterStep (stepEq (y := (4072213 + 4478976 * t)) (by omega))
    (iterStep (stepEq (y := (6108320 + 6718464 * t)) (by omega))
    (iterStep (stepEq (y := (3054160 + 3359232 * t)) (by omega))
    (iterStep (stepEq (y := (1527080 + 1679616 * t)) (by omega))
    (iterStep (stepEq (y := (763540 + 839808 * t)) (by omega))
    (iterStep (stepEq (y := (381770 + 419904 * t)) (by omega))
    (iterStep (stepEq (y := (190885 + 209952 * t)) (by omega))
    (iterStep (stepEq (y := (286328 + 314928 * t)) (by omega))
    (iterStep (stepEq (y := (143164 + 157464 * t)) (by omega))
    (iterStep (stepEq (y := (71582 + 78732 * t)) (by omega))
    (iterStep (stepEq (y := (35791 + 39366 * t)) (by omega))
    (iterStep (stepEq (y := (53687 + 59049 * t)) (by omega))
    (rfl)))))))))))))))))))
  unfold Profile
  rw [show 10 + 144 * (14896 + 16384 * t) = (2145034 + 2359296 * t) by omega,
      show 89 + 1296 * (14896 + 16384 * t) = (19305305 + 21233664 * t) by omega]
  exact meetLabel hp hl hr

theorem profile_14_16247 {P : ℕ → Prop} (hp : Invariant P) (t : ℕ) :
    Profile P (16247 + 16384 * t) := by
  have hl : collatzStep^[18] (2339578 + 2359296 * t) = (58556 + 59049 * t) :=
    (iterStep (stepEq (y := (1169789 + 1179648 * t)) (by omega))
    (iterStep (stepEq (y := (1754684 + 1769472 * t)) (by omega))
    (iterStep (stepEq (y := (877342 + 884736 * t)) (by omega))
    (iterStep (stepEq (y := (438671 + 442368 * t)) (by omega))
    (iterStep (stepEq (y := (658007 + 663552 * t)) (by omega))
    (iterStep (stepEq (y := (987011 + 995328 * t)) (by omega))
    (iterStep (stepEq (y := (1480517 + 1492992 * t)) (by omega))
    (iterStep (stepEq (y := (2220776 + 2239488 * t)) (by omega))
    (iterStep (stepEq (y := (1110388 + 1119744 * t)) (by omega))
    (iterStep (stepEq (y := (555194 + 559872 * t)) (by omega))
    (iterStep (stepEq (y := (277597 + 279936 * t)) (by omega))
    (iterStep (stepEq (y := (416396 + 419904 * t)) (by omega))
    (iterStep (stepEq (y := (208198 + 209952 * t)) (by omega))
    (iterStep (stepEq (y := (104099 + 104976 * t)) (by omega))
    (iterStep (stepEq (y := (156149 + 157464 * t)) (by omega))
    (iterStep (stepEq (y := (234224 + 236196 * t)) (by omega))
    (iterStep (stepEq (y := (117112 + 118098 * t)) (by omega))
    (iterStep (stepEq (y := (58556 + 59049 * t)) (by omega))
    (rfl)))))))))))))))))))
  have hr : collatzStep^[18] (21056201 + 21233664 * t) = (58556 + 59049 * t) :=
    (iterStep (stepEq (y := (31584302 + 31850496 * t)) (by omega))
    (iterStep (stepEq (y := (15792151 + 15925248 * t)) (by omega))
    (iterStep (stepEq (y := (23688227 + 23887872 * t)) (by omega))
    (iterStep (stepEq (y := (35532341 + 35831808 * t)) (by omega))
    (iterStep (stepEq (y := (53298512 + 53747712 * t)) (by omega))
    (iterStep (stepEq (y := (26649256 + 26873856 * t)) (by omega))
    (iterStep (stepEq (y := (13324628 + 13436928 * t)) (by omega))
    (iterStep (stepEq (y := (6662314 + 6718464 * t)) (by omega))
    (iterStep (stepEq (y := (3331157 + 3359232 * t)) (by omega))
    (iterStep (stepEq (y := (4996736 + 5038848 * t)) (by omega))
    (iterStep (stepEq (y := (2498368 + 2519424 * t)) (by omega))
    (iterStep (stepEq (y := (1249184 + 1259712 * t)) (by omega))
    (iterStep (stepEq (y := (624592 + 629856 * t)) (by omega))
    (iterStep (stepEq (y := (312296 + 314928 * t)) (by omega))
    (iterStep (stepEq (y := (156148 + 157464 * t)) (by omega))
    (iterStep (stepEq (y := (78074 + 78732 * t)) (by omega))
    (iterStep (stepEq (y := (39037 + 39366 * t)) (by omega))
    (iterStep (stepEq (y := (58556 + 59049 * t)) (by omega))
    (rfl)))))))))))))))))))
  unfold Profile
  rw [show 10 + 144 * (16247 + 16384 * t) = (2339578 + 2359296 * t) by omega,
      show 89 + 1296 * (16247 + 16384 * t) = (21056201 + 21233664 * t) by omega]
  exact meetLabel hp hl hr

/-- Disjoint symbolic progression certificates (depth ≤ 14). -/
def profileCovered (k : ℕ) : Prop :=
  (∃ t : ℕ, k = 1239 + 2048 * t) ∨
  (∃ t : ℕ, k = 2775 + 4096 * t) ∨
  (∃ t : ℕ, k = 1076 + 8192 * t) ∨
  (∃ t : ℕ, k = 3799 + 8192 * t) ∨
  (∃ t : ℕ, k = 7639 + 8192 * t) ∨
  (∃ t : ℕ, k = 343 + 16384 * t) ∨
  (∃ t : ℕ, k = 1495 + 16384 * t) ∨
  (∃ t : ℕ, k = 1751 + 16384 * t) ∨
  (∃ t : ℕ, k = 2740 + 16384 * t) ∨
  (∃ t : ℕ, k = 3124 + 16384 * t) ∨
  (∃ t : ℕ, k = 6695 + 16384 * t) ∨
  (∃ t : ℕ, k = 9016 + 16384 * t) ∨
  (∃ t : ℕ, k = 13148 + 16384 * t) ∨
  (∃ t : ℕ, k = 13335 + 16384 * t) ∨
  (∃ t : ℕ, k = 14719 + 16384 * t) ∨
  (∃ t : ℕ, k = 14896 + 16384 * t) ∨
  (∃ t : ℕ, k = 16247 + 16384 * t)

theorem profile_covered_sound {P : ℕ → Prop} (hp : Invariant P)
    (k : ℕ) (h : profileCovered k) : Profile P k := by
  unfold profileCovered at h
  rcases h with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact profile_11_1239 hp t
  · exact profile_12_2775 hp t
  · exact profile_13_1076 hp t
  · exact profile_13_3799 hp t
  · exact profile_13_7639 hp t
  · exact profile_14_343 hp t
  · exact profile_14_1495 hp t
  · exact profile_14_1751 hp t
  · exact profile_14_2740 hp t
  · exact profile_14_3124 hp t
  · exact profile_14_6695 hp t
  · exact profile_14_9016 hp t
  · exact profile_14_13148 hp t
  · exact profile_14_13335 hp t
  · exact profile_14_14719 hp t
  · exact profile_14_14896 hp t
  · exact profile_14_16247 hp t

private theorem largeLeft (j : ℕ) :
    collatzStep^[9] (3178 + 4608 * j) = (56 + 81 * j) :=
  (iterStep (stepEq (y := (1589 + 2304 * j)) (by omega))
    (iterStep (stepEq (y := (2384 + 3456 * j)) (by omega))
    (iterStep (stepEq (y := (1192 + 1728 * j)) (by omega))
    (iterStep (stepEq (y := (596 + 864 * j)) (by omega))
    (iterStep (stepEq (y := (298 + 432 * j)) (by omega))
    (iterStep (stepEq (y := (149 + 216 * j)) (by omega))
    (iterStep (stepEq (y := (224 + 324 * j)) (by omega))
    (iterStep (stepEq (y := (112 + 162 * j)) (by omega))
    (iterStep (stepEq (y := (56 + 81 * j)) (by omega))
    (rfl))))))))))

private theorem smallLeft (j : ℕ) :
    collatzStep^[4] (298 + 432 * j) = (56 + 81 * j) :=
  (iterStep (stepEq (y := (149 + 216 * j)) (by omega))
    (iterStep (stepEq (y := (224 + 324 * j)) (by omega))
    (iterStep (stepEq (y := (112 + 162 * j)) (by omega))
    (iterStep (stepEq (y := (56 + 81 * j)) (by omega))
    (rfl)))))

private theorem largeRight (j : ℕ) :
    collatzStep^[9] (28601 + 41472 * j) = (4525 + 6561 * j) :=
  (iterStep (stepEq (y := (42902 + 62208 * j)) (by omega))
    (iterStep (stepEq (y := (21451 + 31104 * j)) (by omega))
    (iterStep (stepEq (y := (32177 + 46656 * j)) (by omega))
    (iterStep (stepEq (y := (48266 + 69984 * j)) (by omega))
    (iterStep (stepEq (y := (24133 + 34992 * j)) (by omega))
    (iterStep (stepEq (y := (36200 + 52488 * j)) (by omega))
    (iterStep (stepEq (y := (18100 + 26244 * j)) (by omega))
    (iterStep (stepEq (y := (9050 + 13122 * j)) (by omega))
    (iterStep (stepEq (y := (4525 + 6561 * j)) (by omega))
    (rfl))))))))))

private theorem smallRight (j : ℕ) :
    collatzStep^[4] (2681 + 3888 * j) = (4526 + 6561 * j) :=
  (iterStep (stepEq (y := (4022 + 5832 * j)) (by omega))
    (iterStep (stepEq (y := (2011 + 2916 * j)) (by omega))
    (iterStep (stepEq (y := (3017 + 4374 * j)) (by omega))
    (iterStep (stepEq (y := (4526 + 6561 * j)) (by omega))
    (rfl)))))

/-- Adjacent coalescence transports the larger profile comparison from the
smaller profile comparison. The smaller comparison is an explicit premise,
not a consequence of numerical size in the sparse ordering. -/
theorem profile_of_adjacent {P : ℕ → Prop} (hp : Invariant P) (j : ℕ)
    (small : Profile P (2 + 3 * j)) (adj : Adjacent P j) :
    Profile P (22 + 32 * j) := by
  unfold Profile at small ⊢
  unfold Adjacent at adj
  rw [show 10 + 144 * (2 + 3 * j) = 298 + 432 * j by omega,
      show 89 + 1296 * (2 + 3 * j) = 2681 + 3888 * j by omega] at small
  rw [show 10 + 144 * (22 + 32 * j) = 3178 + 4608 * j by omega,
      show 89 + 1296 * (22 + 32 * j) = 28601 + 41472 * j by omega]
  have bridge := (iterLabel hp (largeLeft j)).trans (iterLabel hp (smallLeft j)).symm
  exact bridge.trans (small.trans ((iterLabel hp (smallRight j)).trans
    (adj.symm.trans (iterLabel hp (largeRight j)).symm)))

/-- Rank-safe transport. In Principia's sparse order, the paid premise must
be established separately (for example, both parents are sparse). -/
theorem profile_of_rank_and_cover {P : ℕ → Prop} (hp : Invariant P)
    (rank : ℕ → ℕ) (j : ℕ)
    (below : ∀ k, rank (10 + 144 * k) < rank (10 + 144 * (22 + 32 * j)) → Profile P k)
    (paid : rank (10 + 144 * (2 + 3 * j)) < rank (10 + 144 * (22 + 32 * j)))
    (h : adjacentCovered j) : Profile P (22 + 32 * j) :=
  profile_of_adjacent hp j (below (2 + 3 * j) paid) (adjacent_covered_sound hp j h)

/-- No rank hypothesis at all for the direct profile certificates. -/
theorem direct_termination_equivalence (k : ℕ) (h : profileCovered k) :
    reachesOne (10 + 144 * k) ↔ reachesOne (9 * (10 + 144 * k) - 1) := by
  rw [show 9 * (10 + 144 * k) - 1 = 89 + 1296 * k by omega]
  exact profile_covered_sound reachesOne_invariant k h

/-- The source-pinned numerical form of Principia's rank, parameterized
by the sparse predicate. No claim about membership in that predicate. -/
def sparseRank (S : ℕ → Prop) [DecidablePred S] (b : ℕ) : ℕ :=
  if S b then b else 1769481 * b

/-- For the adjacent subfamily, the cheap nonsparse window is impossible.
Thus at a sparse larger parent the smaller gate is paid iff it is sparse.
This is stronger than merely observing that its numerical parent is smaller. -/
theorem adjacent_rank_paid_iff (S : ℕ → Prop) [DecidablePred S] (j : ℕ)
    (hS : S (10 + 144 * (22 + 32 * j))) :
    sparseRank S (10 + 144 * (2 + 3 * j)) <
      sparseRank S (10 + 144 * (22 + 32 * j)) ↔
      S (10 + 144 * (2 + 3 * j)) := by
  by_cases hs : S (10 + 144 * (2 + 3 * j))
  · simp [sparseRank, hS, hs] <;> omega
  · simp [sparseRank, hS, hs] <;> omega

theorem profile_of_sparse_gate_and_cover {P : ℕ → Prop} (hp : Invariant P)
    (S : ℕ → Prop) [DecidablePred S] (j : ℕ)
    (large : S (10 + 144 * (22 + 32 * j)))
    (small : S (10 + 144 * (2 + 3 * j)))
    (below : ∀ k, sparseRank S (10 + 144 * k) <
      sparseRank S (10 + 144 * (22 + 32 * j)) → Profile P k)
    (h : adjacentCovered j) : Profile P (22 + 32 * j) :=
  profile_of_rank_and_cover hp (sparseRank S) j below
    ((adjacent_rank_paid_iff S j large).mpr small) h

end Collatz.Profile214Bridge

#print axioms Collatz.Profile214Bridge.reachesOne_invariant
#print axioms Collatz.Profile214Bridge.adjacent_covered_sound
#print axioms Collatz.Profile214Bridge.profile_covered_sound
#print axioms Collatz.Profile214Bridge.profile_of_adjacent
#print axioms Collatz.Profile214Bridge.profile_of_rank_and_cover
#print axioms Collatz.Profile214Bridge.direct_termination_equivalence

#print axioms Collatz.Profile214Bridge.adjacent_rank_paid_iff
#print axioms Collatz.Profile214Bridge.profile_of_sparse_gate_and_cover
