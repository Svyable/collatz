import Collatz.Engine

/-! Independently generated affine orbit meetings for the profile214 and adjacent
families exposed by PrincipiaMathOrg/collatz-low-clocks PR #8. Every parity
and affine equality is checked by arithmetic; no external theorem is imported.
The adjacent rows do not by themselves discharge the sparse-rank parent debt. -/

namespace Collatz.Profile214

private theorem step_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    {x y : ℕ} (h : (x % 2 = 0 ∧ 2 * y = x) ∨
      (x % 2 = 1 ∧ 2 * y = 3 * x + 1)) : P x ↔ P y := by
  have e : collatzStep x = y := by
    unfold collatzStep
    split_ifs <;> omega
  simpa only [e] using hp x

/-- Uniform meeting after 3 and 3 shortcut steps, respectively. -/
theorem adjacent_7_mod_8 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    P (4525 + 6561 * (7 + 8 * t)) ↔ P (4526 + 6561 * (7 + 8 * t)) := by
  rw [show 4525 + 6561 * (7 + 8 * t) = 50452 + 52488 * t by omega,
      show 4526 + 6561 * (7 + 8 * t) = 50453 + 52488 * t by omega]
  calc
    P (50452 + 52488 * t) ↔ P (25226 + 26244 * t) := step_label hp (by omega)
    _ ↔ P (12613 + 13122 * t) := step_label hp (by omega)
    _ ↔ P (18920 + 19683 * t) := step_label hp (by omega)
    _ ↔ P (37840 + 39366 * t) := (step_label hp (x := (37840 + 39366 * t)) (y := (18920 + 19683 * t)) (by omega)).symm
    _ ↔ P (75680 + 78732 * t) := (step_label hp (x := (75680 + 78732 * t)) (y := (37840 + 39366 * t)) (by omega)).symm
    _ ↔ P (50453 + 52488 * t) := (step_label hp (x := (50453 + 52488 * t)) (y := (75680 + 78732 * t)) (by omega)).symm

/-- Uniform meeting after 4 and 4 shortcut steps, respectively. -/
theorem adjacent_5_mod_16 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    P (4525 + 6561 * (5 + 16 * t)) ↔ P (4526 + 6561 * (5 + 16 * t)) := by
  rw [show 4525 + 6561 * (5 + 16 * t) = 37330 + 104976 * t by omega,
      show 4526 + 6561 * (5 + 16 * t) = 37331 + 104976 * t by omega]
  calc
    P (37330 + 104976 * t) ↔ P (18665 + 52488 * t) := step_label hp (by omega)
    _ ↔ P (27998 + 78732 * t) := step_label hp (by omega)
    _ ↔ P (13999 + 39366 * t) := step_label hp (by omega)
    _ ↔ P (20999 + 59049 * t) := step_label hp (by omega)
    _ ↔ P (41998 + 118098 * t) := (step_label hp (x := (41998 + 118098 * t)) (y := (20999 + 59049 * t)) (by omega)).symm
    _ ↔ P (83996 + 236196 * t) := (step_label hp (x := (83996 + 236196 * t)) (y := (41998 + 118098 * t)) (by omega)).symm
    _ ↔ P (55997 + 157464 * t) := (step_label hp (x := (55997 + 157464 * t)) (y := (83996 + 236196 * t)) (by omega)).symm
    _ ↔ P (37331 + 104976 * t) := (step_label hp (x := (37331 + 104976 * t)) (y := (55997 + 157464 * t)) (by omega)).symm

/-- Uniform meeting after 5 and 5 shortcut steps, respectively. -/
theorem adjacent_9_mod_32 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    P (4525 + 6561 * (9 + 32 * t)) ↔ P (4526 + 6561 * (9 + 32 * t)) := by
  rw [show 4525 + 6561 * (9 + 32 * t) = 63574 + 209952 * t by omega,
      show 4526 + 6561 * (9 + 32 * t) = 63575 + 209952 * t by omega]
  calc
    P (63574 + 209952 * t) ↔ P (31787 + 104976 * t) := step_label hp (by omega)
    _ ↔ P (47681 + 157464 * t) := step_label hp (by omega)
    _ ↔ P (71522 + 236196 * t) := step_label hp (by omega)
    _ ↔ P (35761 + 118098 * t) := step_label hp (by omega)
    _ ↔ P (53642 + 177147 * t) := step_label hp (by omega)
    _ ↔ P (107284 + 354294 * t) := (step_label hp (x := (107284 + 354294 * t)) (y := (53642 + 177147 * t)) (by omega)).symm
    _ ↔ P (214568 + 708588 * t) := (step_label hp (x := (214568 + 708588 * t)) (y := (107284 + 354294 * t)) (by omega)).symm
    _ ↔ P (143045 + 472392 * t) := (step_label hp (x := (143045 + 472392 * t)) (y := (214568 + 708588 * t)) (by omega)).symm
    _ ↔ P (95363 + 314928 * t) := (step_label hp (x := (95363 + 314928 * t)) (y := (143045 + 472392 * t)) (by omega)).symm
    _ ↔ P (63575 + 209952 * t) := (step_label hp (x := (63575 + 209952 * t)) (y := (95363 + 314928 * t)) (by omega)).symm

/-- Uniform meeting after 5 and 5 shortcut steps, respectively. -/
theorem adjacent_24_mod_32 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    P (4525 + 6561 * (24 + 32 * t)) ↔ P (4526 + 6561 * (24 + 32 * t)) := by
  rw [show 4525 + 6561 * (24 + 32 * t) = 161989 + 209952 * t by omega,
      show 4526 + 6561 * (24 + 32 * t) = 161990 + 209952 * t by omega]
  calc
    P (161989 + 209952 * t) ↔ P (242984 + 314928 * t) := step_label hp (by omega)
    _ ↔ P (121492 + 157464 * t) := step_label hp (by omega)
    _ ↔ P (60746 + 78732 * t) := step_label hp (by omega)
    _ ↔ P (30373 + 39366 * t) := step_label hp (by omega)
    _ ↔ P (45560 + 59049 * t) := step_label hp (by omega)
    _ ↔ P (91120 + 118098 * t) := (step_label hp (x := (91120 + 118098 * t)) (y := (45560 + 59049 * t)) (by omega)).symm
    _ ↔ P (182240 + 236196 * t) := (step_label hp (x := (182240 + 236196 * t)) (y := (91120 + 118098 * t)) (by omega)).symm
    _ ↔ P (121493 + 157464 * t) := (step_label hp (x := (121493 + 157464 * t)) (y := (182240 + 236196 * t)) (by omega)).symm
    _ ↔ P (80995 + 104976 * t) := (step_label hp (x := (80995 + 104976 * t)) (y := (121493 + 157464 * t)) (by omega)).symm
    _ ↔ P (161990 + 209952 * t) := (step_label hp (x := (161990 + 209952 * t)) (y := (80995 + 104976 * t)) (by omega)).symm

/-- Uniform meeting after 6 and 6 shortcut steps, respectively. -/
theorem adjacent_0_mod_64 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    P (4525 + 6561 * (0 + 64 * t)) ↔ P (4526 + 6561 * (0 + 64 * t)) := by
  rw [show 4525 + 6561 * (0 + 64 * t) = 4525 + 419904 * t by omega,
      show 4526 + 6561 * (0 + 64 * t) = 4526 + 419904 * t by omega]
  calc
    P (4525 + 419904 * t) ↔ P (6788 + 629856 * t) := step_label hp (by omega)
    _ ↔ P (3394 + 314928 * t) := step_label hp (by omega)
    _ ↔ P (1697 + 157464 * t) := step_label hp (by omega)
    _ ↔ P (2546 + 236196 * t) := step_label hp (by omega)
    _ ↔ P (1273 + 118098 * t) := step_label hp (by omega)
    _ ↔ P (1910 + 177147 * t) := step_label hp (by omega)
    _ ↔ P (3820 + 354294 * t) := (step_label hp (x := (3820 + 354294 * t)) (y := (1910 + 177147 * t)) (by omega)).symm
    _ ↔ P (7640 + 708588 * t) := (step_label hp (x := (7640 + 708588 * t)) (y := (3820 + 354294 * t)) (by omega)).symm
    _ ↔ P (5093 + 472392 * t) := (step_label hp (x := (5093 + 472392 * t)) (y := (7640 + 708588 * t)) (by omega)).symm
    _ ↔ P (3395 + 314928 * t) := (step_label hp (x := (3395 + 314928 * t)) (y := (5093 + 472392 * t)) (by omega)).symm
    _ ↔ P (2263 + 209952 * t) := (step_label hp (x := (2263 + 209952 * t)) (y := (3395 + 314928 * t)) (by omega)).symm
    _ ↔ P (4526 + 419904 * t) := (step_label hp (x := (4526 + 419904 * t)) (y := (2263 + 209952 * t)) (by omega)).symm

/-- Uniform meeting after 6 and 6 shortcut steps, respectively. -/
theorem adjacent_1_mod_64 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    P (4525 + 6561 * (1 + 64 * t)) ↔ P (4526 + 6561 * (1 + 64 * t)) := by
  rw [show 4525 + 6561 * (1 + 64 * t) = 11086 + 419904 * t by omega,
      show 4526 + 6561 * (1 + 64 * t) = 11087 + 419904 * t by omega]
  calc
    P (11086 + 419904 * t) ↔ P (5543 + 209952 * t) := step_label hp (by omega)
    _ ↔ P (8315 + 314928 * t) := step_label hp (by omega)
    _ ↔ P (12473 + 472392 * t) := step_label hp (by omega)
    _ ↔ P (18710 + 708588 * t) := step_label hp (by omega)
    _ ↔ P (9355 + 354294 * t) := step_label hp (by omega)
    _ ↔ P (14033 + 531441 * t) := step_label hp (by omega)
    _ ↔ P (28066 + 1062882 * t) := (step_label hp (x := (28066 + 1062882 * t)) (y := (14033 + 531441 * t)) (by omega)).symm
    _ ↔ P (56132 + 2125764 * t) := (step_label hp (x := (56132 + 2125764 * t)) (y := (28066 + 1062882 * t)) (by omega)).symm
    _ ↔ P (37421 + 1417176 * t) := (step_label hp (x := (37421 + 1417176 * t)) (y := (56132 + 2125764 * t)) (by omega)).symm
    _ ↔ P (24947 + 944784 * t) := (step_label hp (x := (24947 + 944784 * t)) (y := (37421 + 1417176 * t)) (by omega)).symm
    _ ↔ P (16631 + 629856 * t) := (step_label hp (x := (16631 + 629856 * t)) (y := (24947 + 944784 * t)) (by omega)).symm
    _ ↔ P (11087 + 419904 * t) := (step_label hp (x := (11087 + 419904 * t)) (y := (16631 + 629856 * t)) (by omega)).symm

/-- Uniform meeting after 7 and 7 shortcut steps, respectively. -/
theorem adjacent_4_mod_128 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    P (4525 + 6561 * (4 + 128 * t)) ↔ P (4526 + 6561 * (4 + 128 * t)) := by
  rw [show 4525 + 6561 * (4 + 128 * t) = 30769 + 839808 * t by omega,
      show 4526 + 6561 * (4 + 128 * t) = 30770 + 839808 * t by omega]
  calc
    P (30769 + 839808 * t) ↔ P (46154 + 1259712 * t) := step_label hp (by omega)
    _ ↔ P (23077 + 629856 * t) := step_label hp (by omega)
    _ ↔ P (34616 + 944784 * t) := step_label hp (by omega)
    _ ↔ P (17308 + 472392 * t) := step_label hp (by omega)
    _ ↔ P (8654 + 236196 * t) := step_label hp (by omega)
    _ ↔ P (4327 + 118098 * t) := step_label hp (by omega)
    _ ↔ P (6491 + 177147 * t) := step_label hp (by omega)
    _ ↔ P (12982 + 354294 * t) := (step_label hp (x := (12982 + 354294 * t)) (y := (6491 + 177147 * t)) (by omega)).symm
    _ ↔ P (25964 + 708588 * t) := (step_label hp (x := (25964 + 708588 * t)) (y := (12982 + 354294 * t)) (by omega)).symm
    _ ↔ P (17309 + 472392 * t) := (step_label hp (x := (17309 + 472392 * t)) (y := (25964 + 708588 * t)) (by omega)).symm
    _ ↔ P (11539 + 314928 * t) := (step_label hp (x := (11539 + 314928 * t)) (y := (17309 + 472392 * t)) (by omega)).symm
    _ ↔ P (23078 + 629856 * t) := (step_label hp (x := (23078 + 629856 * t)) (y := (11539 + 314928 * t)) (by omega)).symm
    _ ↔ P (15385 + 419904 * t) := (step_label hp (x := (15385 + 419904 * t)) (y := (23078 + 629856 * t)) (by omega)).symm
    _ ↔ P (30770 + 839808 * t) := (step_label hp (x := (30770 + 839808 * t)) (y := (15385 + 419904 * t)) (by omega)).symm

/-- Uniform meeting after 7 and 7 shortcut steps, respectively. -/
theorem adjacent_17_mod_128 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    P (4525 + 6561 * (17 + 128 * t)) ↔ P (4526 + 6561 * (17 + 128 * t)) := by
  rw [show 4525 + 6561 * (17 + 128 * t) = 116062 + 839808 * t by omega,
      show 4526 + 6561 * (17 + 128 * t) = 116063 + 839808 * t by omega]
  calc
    P (116062 + 839808 * t) ↔ P (58031 + 419904 * t) := step_label hp (by omega)
    _ ↔ P (87047 + 629856 * t) := step_label hp (by omega)
    _ ↔ P (130571 + 944784 * t) := step_label hp (by omega)
    _ ↔ P (195857 + 1417176 * t) := step_label hp (by omega)
    _ ↔ P (293786 + 2125764 * t) := step_label hp (by omega)
    _ ↔ P (146893 + 1062882 * t) := step_label hp (by omega)
    _ ↔ P (220340 + 1594323 * t) := step_label hp (by omega)
    _ ↔ P (440680 + 3188646 * t) := (step_label hp (x := (440680 + 3188646 * t)) (y := (220340 + 1594323 * t)) (by omega)).symm
    _ ↔ P (881360 + 6377292 * t) := (step_label hp (x := (881360 + 6377292 * t)) (y := (440680 + 3188646 * t)) (by omega)).symm
    _ ↔ P (587573 + 4251528 * t) := (step_label hp (x := (587573 + 4251528 * t)) (y := (881360 + 6377292 * t)) (by omega)).symm
    _ ↔ P (391715 + 2834352 * t) := (step_label hp (x := (391715 + 2834352 * t)) (y := (587573 + 4251528 * t)) (by omega)).symm
    _ ↔ P (261143 + 1889568 * t) := (step_label hp (x := (261143 + 1889568 * t)) (y := (391715 + 2834352 * t)) (by omega)).symm
    _ ↔ P (174095 + 1259712 * t) := (step_label hp (x := (174095 + 1259712 * t)) (y := (261143 + 1889568 * t)) (by omega)).symm
    _ ↔ P (116063 + 839808 * t) := (step_label hp (x := (116063 + 839808 * t)) (y := (174095 + 1259712 * t)) (by omega)).symm

/-- Uniform meeting after 7 and 7 shortcut steps, respectively. -/
theorem adjacent_112_mod_128 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    P (4525 + 6561 * (112 + 128 * t)) ↔ P (4526 + 6561 * (112 + 128 * t)) := by
  rw [show 4525 + 6561 * (112 + 128 * t) = 739357 + 839808 * t by omega,
      show 4526 + 6561 * (112 + 128 * t) = 739358 + 839808 * t by omega]
  calc
    P (739357 + 839808 * t) ↔ P (1109036 + 1259712 * t) := step_label hp (by omega)
    _ ↔ P (554518 + 629856 * t) := step_label hp (by omega)
    _ ↔ P (277259 + 314928 * t) := step_label hp (by omega)
    _ ↔ P (415889 + 472392 * t) := step_label hp (by omega)
    _ ↔ P (623834 + 708588 * t) := step_label hp (by omega)
    _ ↔ P (311917 + 354294 * t) := step_label hp (by omega)
    _ ↔ P (467876 + 531441 * t) := step_label hp (by omega)
    _ ↔ P (935752 + 1062882 * t) := (step_label hp (x := (935752 + 1062882 * t)) (y := (467876 + 531441 * t)) (by omega)).symm
    _ ↔ P (1871504 + 2125764 * t) := (step_label hp (x := (1871504 + 2125764 * t)) (y := (935752 + 1062882 * t)) (by omega)).symm
    _ ↔ P (1247669 + 1417176 * t) := (step_label hp (x := (1247669 + 1417176 * t)) (y := (1871504 + 2125764 * t)) (by omega)).symm
    _ ↔ P (831779 + 944784 * t) := (step_label hp (x := (831779 + 944784 * t)) (y := (1247669 + 1417176 * t)) (by omega)).symm
    _ ↔ P (554519 + 629856 * t) := (step_label hp (x := (554519 + 629856 * t)) (y := (831779 + 944784 * t)) (by omega)).symm
    _ ↔ P (369679 + 419904 * t) := (step_label hp (x := (369679 + 419904 * t)) (y := (554519 + 629856 * t)) (by omega)).symm
    _ ↔ P (739358 + 839808 * t) := (step_label hp (x := (739358 + 839808 * t)) (y := (369679 + 419904 * t)) (by omega)).symm

/-- Uniform meeting after 8 and 8 shortcut steps, respectively. -/
theorem adjacent_16_mod_256 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    P (4525 + 6561 * (16 + 256 * t)) ↔ P (4526 + 6561 * (16 + 256 * t)) := by
  rw [show 4525 + 6561 * (16 + 256 * t) = 109501 + 1679616 * t by omega,
      show 4526 + 6561 * (16 + 256 * t) = 109502 + 1679616 * t by omega]
  calc
    P (109501 + 1679616 * t) ↔ P (164252 + 2519424 * t) := step_label hp (by omega)
    _ ↔ P (82126 + 1259712 * t) := step_label hp (by omega)
    _ ↔ P (41063 + 629856 * t) := step_label hp (by omega)
    _ ↔ P (61595 + 944784 * t) := step_label hp (by omega)
    _ ↔ P (92393 + 1417176 * t) := step_label hp (by omega)
    _ ↔ P (138590 + 2125764 * t) := step_label hp (by omega)
    _ ↔ P (69295 + 1062882 * t) := step_label hp (by omega)
    _ ↔ P (103943 + 1594323 * t) := step_label hp (by omega)
    _ ↔ P (207886 + 3188646 * t) := (step_label hp (x := (207886 + 3188646 * t)) (y := (103943 + 1594323 * t)) (by omega)).symm
    _ ↔ P (415772 + 6377292 * t) := (step_label hp (x := (415772 + 6377292 * t)) (y := (207886 + 3188646 * t)) (by omega)).symm
    _ ↔ P (277181 + 4251528 * t) := (step_label hp (x := (277181 + 4251528 * t)) (y := (415772 + 6377292 * t)) (by omega)).symm
    _ ↔ P (184787 + 2834352 * t) := (step_label hp (x := (184787 + 2834352 * t)) (y := (277181 + 4251528 * t)) (by omega)).symm
    _ ↔ P (123191 + 1889568 * t) := (step_label hp (x := (123191 + 1889568 * t)) (y := (184787 + 2834352 * t)) (by omega)).symm
    _ ↔ P (82127 + 1259712 * t) := (step_label hp (x := (82127 + 1259712 * t)) (y := (123191 + 1889568 * t)) (by omega)).symm
    _ ↔ P (54751 + 839808 * t) := (step_label hp (x := (54751 + 839808 * t)) (y := (82127 + 1259712 * t)) (by omega)).symm
    _ ↔ P (109502 + 1679616 * t) := (step_label hp (x := (109502 + 1679616 * t)) (y := (54751 + 839808 * t)) (by omega)).symm

/-- Uniform meeting after 8 and 8 shortcut steps, respectively. -/
theorem adjacent_100_mod_256 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    P (4525 + 6561 * (100 + 256 * t)) ↔ P (4526 + 6561 * (100 + 256 * t)) := by
  rw [show 4525 + 6561 * (100 + 256 * t) = 660625 + 1679616 * t by omega,
      show 4526 + 6561 * (100 + 256 * t) = 660626 + 1679616 * t by omega]
  calc
    P (660625 + 1679616 * t) ↔ P (990938 + 2519424 * t) := step_label hp (by omega)
    _ ↔ P (495469 + 1259712 * t) := step_label hp (by omega)
    _ ↔ P (743204 + 1889568 * t) := step_label hp (by omega)
    _ ↔ P (371602 + 944784 * t) := step_label hp (by omega)
    _ ↔ P (185801 + 472392 * t) := step_label hp (by omega)
    _ ↔ P (278702 + 708588 * t) := step_label hp (by omega)
    _ ↔ P (139351 + 354294 * t) := step_label hp (by omega)
    _ ↔ P (209027 + 531441 * t) := step_label hp (by omega)
    _ ↔ P (418054 + 1062882 * t) := (step_label hp (x := (418054 + 1062882 * t)) (y := (209027 + 531441 * t)) (by omega)).symm
    _ ↔ P (836108 + 2125764 * t) := (step_label hp (x := (836108 + 2125764 * t)) (y := (418054 + 1062882 * t)) (by omega)).symm
    _ ↔ P (557405 + 1417176 * t) := (step_label hp (x := (557405 + 1417176 * t)) (y := (836108 + 2125764 * t)) (by omega)).symm
    _ ↔ P (371603 + 944784 * t) := (step_label hp (x := (371603 + 944784 * t)) (y := (557405 + 1417176 * t)) (by omega)).symm
    _ ↔ P (247735 + 629856 * t) := (step_label hp (x := (247735 + 629856 * t)) (y := (371603 + 944784 * t)) (by omega)).symm
    _ ↔ P (495470 + 1259712 * t) := (step_label hp (x := (495470 + 1259712 * t)) (y := (247735 + 629856 * t)) (by omega)).symm
    _ ↔ P (330313 + 839808 * t) := (step_label hp (x := (330313 + 839808 * t)) (y := (495470 + 1259712 * t)) (by omega)).symm
    _ ↔ P (660626 + 1679616 * t) := (step_label hp (x := (660626 + 1679616 * t)) (y := (330313 + 839808 * t)) (by omega)).symm

/-- Uniform meeting after 8 and 8 shortcut steps, respectively. -/
theorem adjacent_241_mod_256 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    P (4525 + 6561 * (241 + 256 * t)) ↔ P (4526 + 6561 * (241 + 256 * t)) := by
  rw [show 4525 + 6561 * (241 + 256 * t) = 1585726 + 1679616 * t by omega,
      show 4526 + 6561 * (241 + 256 * t) = 1585727 + 1679616 * t by omega]
  calc
    P (1585726 + 1679616 * t) ↔ P (792863 + 839808 * t) := step_label hp (by omega)
    _ ↔ P (1189295 + 1259712 * t) := step_label hp (by omega)
    _ ↔ P (1783943 + 1889568 * t) := step_label hp (by omega)
    _ ↔ P (2675915 + 2834352 * t) := step_label hp (by omega)
    _ ↔ P (4013873 + 4251528 * t) := step_label hp (by omega)
    _ ↔ P (6020810 + 6377292 * t) := step_label hp (by omega)
    _ ↔ P (3010405 + 3188646 * t) := step_label hp (by omega)
    _ ↔ P (4515608 + 4782969 * t) := step_label hp (by omega)
    _ ↔ P (9031216 + 9565938 * t) := (step_label hp (x := (9031216 + 9565938 * t)) (y := (4515608 + 4782969 * t)) (by omega)).symm
    _ ↔ P (18062432 + 19131876 * t) := (step_label hp (x := (18062432 + 19131876 * t)) (y := (9031216 + 9565938 * t)) (by omega)).symm
    _ ↔ P (12041621 + 12754584 * t) := (step_label hp (x := (12041621 + 12754584 * t)) (y := (18062432 + 19131876 * t)) (by omega)).symm
    _ ↔ P (8027747 + 8503056 * t) := (step_label hp (x := (8027747 + 8503056 * t)) (y := (12041621 + 12754584 * t)) (by omega)).symm
    _ ↔ P (5351831 + 5668704 * t) := (step_label hp (x := (5351831 + 5668704 * t)) (y := (8027747 + 8503056 * t)) (by omega)).symm
    _ ↔ P (3567887 + 3779136 * t) := (step_label hp (x := (3567887 + 3779136 * t)) (y := (5351831 + 5668704 * t)) (by omega)).symm
    _ ↔ P (2378591 + 2519424 * t) := (step_label hp (x := (2378591 + 2519424 * t)) (y := (3567887 + 3779136 * t)) (by omega)).symm
    _ ↔ P (1585727 + 1679616 * t) := (step_label hp (x := (1585727 + 1679616 * t)) (y := (2378591 + 2519424 * t)) (by omega)).symm

/-- Uniform meeting after 8 and 8 shortcut steps, respectively. -/
theorem adjacent_246_mod_256 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    P (4525 + 6561 * (246 + 256 * t)) ↔ P (4526 + 6561 * (246 + 256 * t)) := by
  rw [show 4525 + 6561 * (246 + 256 * t) = 1618531 + 1679616 * t by omega,
      show 4526 + 6561 * (246 + 256 * t) = 1618532 + 1679616 * t by omega]
  calc
    P (1618531 + 1679616 * t) ↔ P (2427797 + 2519424 * t) := step_label hp (by omega)
    _ ↔ P (3641696 + 3779136 * t) := step_label hp (by omega)
    _ ↔ P (1820848 + 1889568 * t) := step_label hp (by omega)
    _ ↔ P (910424 + 944784 * t) := step_label hp (by omega)
    _ ↔ P (455212 + 472392 * t) := step_label hp (by omega)
    _ ↔ P (227606 + 236196 * t) := step_label hp (by omega)
    _ ↔ P (113803 + 118098 * t) := step_label hp (by omega)
    _ ↔ P (170705 + 177147 * t) := step_label hp (by omega)
    _ ↔ P (341410 + 354294 * t) := (step_label hp (x := (341410 + 354294 * t)) (y := (170705 + 177147 * t)) (by omega)).symm
    _ ↔ P (682820 + 708588 * t) := (step_label hp (x := (682820 + 708588 * t)) (y := (341410 + 354294 * t)) (by omega)).symm
    _ ↔ P (455213 + 472392 * t) := (step_label hp (x := (455213 + 472392 * t)) (y := (682820 + 708588 * t)) (by omega)).symm
    _ ↔ P (303475 + 314928 * t) := (step_label hp (x := (303475 + 314928 * t)) (y := (455213 + 472392 * t)) (by omega)).symm
    _ ↔ P (606950 + 629856 * t) := (step_label hp (x := (606950 + 629856 * t)) (y := (303475 + 314928 * t)) (by omega)).symm
    _ ↔ P (404633 + 419904 * t) := (step_label hp (x := (404633 + 419904 * t)) (y := (606950 + 629856 * t)) (by omega)).symm
    _ ↔ P (809266 + 839808 * t) := (step_label hp (x := (809266 + 839808 * t)) (y := (404633 + 419904 * t)) (by omega)).symm
    _ ↔ P (1618532 + 1679616 * t) := (step_label hp (x := (1618532 + 1679616 * t)) (y := (809266 + 839808 * t)) (by omega)).symm

/-- Uniform meeting after 15 and 15 shortcut steps, respectively. -/
theorem profile_1239_mod_2048 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    P (10 + 144 * (1239 + 2048 * t)) ↔ P (89 + 1296 * (1239 + 2048 * t)) := by
  rw [show 10 + 144 * (1239 + 2048 * t) = 178426 + 294912 * t by omega,
      show 89 + 1296 * (1239 + 2048 * t) = 1605833 + 2654208 * t by omega]
  calc
    P (178426 + 294912 * t) ↔ P (89213 + 147456 * t) := step_label hp (by omega)
    _ ↔ P (133820 + 221184 * t) := step_label hp (by omega)
    _ ↔ P (66910 + 110592 * t) := step_label hp (by omega)
    _ ↔ P (33455 + 55296 * t) := step_label hp (by omega)
    _ ↔ P (50183 + 82944 * t) := step_label hp (by omega)
    _ ↔ P (75275 + 124416 * t) := step_label hp (by omega)
    _ ↔ P (112913 + 186624 * t) := step_label hp (by omega)
    _ ↔ P (169370 + 279936 * t) := step_label hp (by omega)
    _ ↔ P (84685 + 139968 * t) := step_label hp (by omega)
    _ ↔ P (127028 + 209952 * t) := step_label hp (by omega)
    _ ↔ P (63514 + 104976 * t) := step_label hp (by omega)
    _ ↔ P (31757 + 52488 * t) := step_label hp (by omega)
    _ ↔ P (47636 + 78732 * t) := step_label hp (by omega)
    _ ↔ P (23818 + 39366 * t) := step_label hp (by omega)
    _ ↔ P (11909 + 19683 * t) := step_label hp (by omega)
    _ ↔ P (7939 + 13122 * t) := (step_label hp (x := (7939 + 13122 * t)) (y := (11909 + 19683 * t)) (by omega)).symm
    _ ↔ P (15878 + 26244 * t) := (step_label hp (x := (15878 + 26244 * t)) (y := (7939 + 13122 * t)) (by omega)).symm
    _ ↔ P (31756 + 52488 * t) := (step_label hp (x := (31756 + 52488 * t)) (y := (15878 + 26244 * t)) (by omega)).symm
    _ ↔ P (63512 + 104976 * t) := (step_label hp (x := (63512 + 104976 * t)) (y := (31756 + 52488 * t)) (by omega)).symm
    _ ↔ P (127024 + 209952 * t) := (step_label hp (x := (127024 + 209952 * t)) (y := (63512 + 104976 * t)) (by omega)).symm
    _ ↔ P (254048 + 419904 * t) := (step_label hp (x := (254048 + 419904 * t)) (y := (127024 + 209952 * t)) (by omega)).symm
    _ ↔ P (508096 + 839808 * t) := (step_label hp (x := (508096 + 839808 * t)) (y := (254048 + 419904 * t)) (by omega)).symm
    _ ↔ P (1016192 + 1679616 * t) := (step_label hp (x := (1016192 + 1679616 * t)) (y := (508096 + 839808 * t)) (by omega)).symm
    _ ↔ P (2032384 + 3359232 * t) := (step_label hp (x := (2032384 + 3359232 * t)) (y := (1016192 + 1679616 * t)) (by omega)).symm
    _ ↔ P (4064768 + 6718464 * t) := (step_label hp (x := (4064768 + 6718464 * t)) (y := (2032384 + 3359232 * t)) (by omega)).symm
    _ ↔ P (2709845 + 4478976 * t) := (step_label hp (x := (2709845 + 4478976 * t)) (y := (4064768 + 6718464 * t)) (by omega)).symm
    _ ↔ P (1806563 + 2985984 * t) := (step_label hp (x := (1806563 + 2985984 * t)) (y := (2709845 + 4478976 * t)) (by omega)).symm
    _ ↔ P (1204375 + 1990656 * t) := (step_label hp (x := (1204375 + 1990656 * t)) (y := (1806563 + 2985984 * t)) (by omega)).symm
    _ ↔ P (2408750 + 3981312 * t) := (step_label hp (x := (2408750 + 3981312 * t)) (y := (1204375 + 1990656 * t)) (by omega)).symm
    _ ↔ P (1605833 + 2654208 * t) := (step_label hp (x := (1605833 + 2654208 * t)) (y := (2408750 + 3981312 * t)) (by omega)).symm

/-- Uniform meeting after 16 and 16 shortcut steps, respectively. -/
theorem profile_2775_mod_4096 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    P (10 + 144 * (2775 + 4096 * t)) ↔ P (89 + 1296 * (2775 + 4096 * t)) := by
  rw [show 10 + 144 * (2775 + 4096 * t) = 399610 + 589824 * t by omega,
      show 89 + 1296 * (2775 + 4096 * t) = 3596489 + 5308416 * t by omega]
  calc
    P (399610 + 589824 * t) ↔ P (199805 + 294912 * t) := step_label hp (by omega)
    _ ↔ P (299708 + 442368 * t) := step_label hp (by omega)
    _ ↔ P (149854 + 221184 * t) := step_label hp (by omega)
    _ ↔ P (74927 + 110592 * t) := step_label hp (by omega)
    _ ↔ P (112391 + 165888 * t) := step_label hp (by omega)
    _ ↔ P (168587 + 248832 * t) := step_label hp (by omega)
    _ ↔ P (252881 + 373248 * t) := step_label hp (by omega)
    _ ↔ P (379322 + 559872 * t) := step_label hp (by omega)
    _ ↔ P (189661 + 279936 * t) := step_label hp (by omega)
    _ ↔ P (284492 + 419904 * t) := step_label hp (by omega)
    _ ↔ P (142246 + 209952 * t) := step_label hp (by omega)
    _ ↔ P (71123 + 104976 * t) := step_label hp (by omega)
    _ ↔ P (106685 + 157464 * t) := step_label hp (by omega)
    _ ↔ P (160028 + 236196 * t) := step_label hp (by omega)
    _ ↔ P (80014 + 118098 * t) := step_label hp (by omega)
    _ ↔ P (40007 + 59049 * t) := step_label hp (by omega)
    _ ↔ P (26671 + 39366 * t) := (step_label hp (x := (26671 + 39366 * t)) (y := (40007 + 59049 * t)) (by omega)).symm
    _ ↔ P (53342 + 78732 * t) := (step_label hp (x := (53342 + 78732 * t)) (y := (26671 + 39366 * t)) (by omega)).symm
    _ ↔ P (35561 + 52488 * t) := (step_label hp (x := (35561 + 52488 * t)) (y := (53342 + 78732 * t)) (by omega)).symm
    _ ↔ P (71122 + 104976 * t) := (step_label hp (x := (71122 + 104976 * t)) (y := (35561 + 52488 * t)) (by omega)).symm
    _ ↔ P (142244 + 209952 * t) := (step_label hp (x := (142244 + 209952 * t)) (y := (71122 + 104976 * t)) (by omega)).symm
    _ ↔ P (284488 + 419904 * t) := (step_label hp (x := (284488 + 419904 * t)) (y := (142244 + 209952 * t)) (by omega)).symm
    _ ↔ P (568976 + 839808 * t) := (step_label hp (x := (568976 + 839808 * t)) (y := (284488 + 419904 * t)) (by omega)).symm
    _ ↔ P (1137952 + 1679616 * t) := (step_label hp (x := (1137952 + 1679616 * t)) (y := (568976 + 839808 * t)) (by omega)).symm
    _ ↔ P (2275904 + 3359232 * t) := (step_label hp (x := (2275904 + 3359232 * t)) (y := (1137952 + 1679616 * t)) (by omega)).symm
    _ ↔ P (4551808 + 6718464 * t) := (step_label hp (x := (4551808 + 6718464 * t)) (y := (2275904 + 3359232 * t)) (by omega)).symm
    _ ↔ P (9103616 + 13436928 * t) := (step_label hp (x := (9103616 + 13436928 * t)) (y := (4551808 + 6718464 * t)) (by omega)).symm
    _ ↔ P (6069077 + 8957952 * t) := (step_label hp (x := (6069077 + 8957952 * t)) (y := (9103616 + 13436928 * t)) (by omega)).symm
    _ ↔ P (4046051 + 5971968 * t) := (step_label hp (x := (4046051 + 5971968 * t)) (y := (6069077 + 8957952 * t)) (by omega)).symm
    _ ↔ P (2697367 + 3981312 * t) := (step_label hp (x := (2697367 + 3981312 * t)) (y := (4046051 + 5971968 * t)) (by omega)).symm
    _ ↔ P (5394734 + 7962624 * t) := (step_label hp (x := (5394734 + 7962624 * t)) (y := (2697367 + 3981312 * t)) (by omega)).symm
    _ ↔ P (3596489 + 5308416 * t) := (step_label hp (x := (3596489 + 5308416 * t)) (y := (5394734 + 7962624 * t)) (by omega)).symm

end Collatz.Profile214

#print axioms Collatz.Profile214.adjacent_7_mod_8
#print axioms Collatz.Profile214.adjacent_5_mod_16
#print axioms Collatz.Profile214.adjacent_9_mod_32
#print axioms Collatz.Profile214.adjacent_24_mod_32
#print axioms Collatz.Profile214.adjacent_0_mod_64
#print axioms Collatz.Profile214.adjacent_1_mod_64
#print axioms Collatz.Profile214.adjacent_4_mod_128
#print axioms Collatz.Profile214.adjacent_17_mod_128
#print axioms Collatz.Profile214.adjacent_112_mod_128
#print axioms Collatz.Profile214.adjacent_16_mod_256
#print axioms Collatz.Profile214.adjacent_100_mod_256
#print axioms Collatz.Profile214.adjacent_241_mod_256
#print axioms Collatz.Profile214.adjacent_246_mod_256
#print axioms Collatz.Profile214.profile_1239_mod_2048
#print axioms Collatz.Profile214.profile_2775_mod_4096
