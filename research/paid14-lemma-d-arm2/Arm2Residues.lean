import PaidMach

/-! # Arm-2 uniform words on further residue subclasses

Extends `Arm2.lean` (uniform word on `j ≡ 7 (mod 8)` transporting
arm 2 `4526 + 6561j` to `9B(j) - 1 = 28601 + 41472j`) to subclasses
of the other residue classes mod 8, found by exact BFS over affine
states `(A, B)` for `x = A·k + B`, `j = mod·k + r` (moves
`D/H/O/P` valid for all `k` iff the displayed parity/mod-3
conditions on `(A, B)` hold; `arm2_bfs_residues.py`):

* `j ≡ 5 (mod 16)`: word `OOHHPDPDDDDPDPPDP` (17 moves)
* `j ≡ 0 (mod 64)`: word `HOOOHHPDPDDPDDDPDPPDP` (21 moves)
* `j ≡ 1 (mod 64)`: word `OOOOHHPDPPPDDDDPDPPDP` (21 moves)
* `j ≡ 4 (mod 128)`: word `HOHOOHHPDDDPDPDDDPDPPDP` (23 moves)
* `j ≡ 246 (mod 256)` (`6 mod 8`): word `HHOHOOHHPDDDDDPPDDDPDPPDP`
  (25 moves; BFS-verified, Lean proof blocked by omega recursion
  depth at coefficients ~10^7 — not claimed as Lean-checked)

BFS census (exact, depth-bounded): mod 512, depth ≤ 35, words exist
for 164/512 classes — all of `7 mod 8`, half of `5 mod 8`, 30/64 of
`0 mod 8`, 30/64 of `1 mod 8`, 6/64 of `4 mod 8`, 2/64 of
`6 mod 8`, and none of `2 mod 8` or `3 mod 8` within the bound.
The `2/3 mod 8` absence is a bounded-search constraint, not an
obstruction theorem (no preserved predicate is claimed); it is
consistent with the `j = 17587 ≡ 3 (mod 8)` matching-label
obstruction (no path ≤ 68, cap `10^14`). Scope per theorem: one
subclass, matching label `9B - 1`; `B ∈ S` remains per-instance.
-/

namespace PaidCerts

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

theorem labelD {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    (x : ℕ) : P (2 * x) ↔ P x := by
  have h : collatzStep (2 * x) = x := by
    unfold collatzStep
    simp
  have h2 := hp (2 * x)
  rw [h] at h2
  exact h2

theorem labelH {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    (x : ℕ) (hx : x % 2 = 0) : P (x / 2) ↔ P x := by
  have h : collatzStep x = x / 2 := by
    unfold collatzStep
    simp [hx]
  rw [← h]
  exact (hp x).symm

theorem labelO {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    (x : ℕ) (hx : x % 2 = 1) : P ((3 * x + 1) / 2) ↔ P x := by
  have h : collatzStep x = (3 * x + 1) / 2 := by
    unfold collatzStep
    simp [show ¬ x % 2 = 0 by omega]
  rw [← h]
  exact (hp x).symm

theorem labelP {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    (x : ℕ) (hx : x % 3 = 2) : P ((2 * x - 1) / 3) ↔ P x := by
  have h : collatzStep ((2 * x - 1) / 3) = x := by
    unfold collatzStep
    simp [show ¬ ((2 * x - 1) / 3) % 2 = 0 by omega]
    omega
  have h2 := hp ((2 * x - 1) / 3)
  rw [h] at h2
  exact h2

/-- Arm 2, uniform on `j = 16k + 5`: word `OOHHPDPDDDDPDPPDP` transports
`4526 + 6561 * (16 * k + 5)` to `28601 + 41472 * (16 * k + 5)`. -/
theorem arm2_word_5mod16 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    (k : ℕ) :
    P (4526 + 6561 * (16 * k + 5)) ↔ P (28601 + 41472 * (16 * k + 5)) := by
  have h1 : 4526 + 6561 * (16 * k + 5) = 37331 + 104976 * k := by omega
  have h2 : 28601 + 41472 * (16 * k + 5) = 235961 + 663552 * k := by omega
  rw [h1, h2]
  have step0 : P (37331 + 104976 * k) ↔ P (55997 + 157464 * k) := by
    have h := (labelO hp (37331 + 104976 * k) (by omega)).symm
    rwa [show (3 * (37331 + 104976 * k) + 1) / 2 = 55997 + 157464 * k by omega] at h
  have step1 : P (55997 + 157464 * k) ↔ P (83996 + 236196 * k) := by
    have h := (labelO hp (55997 + 157464 * k) (by omega)).symm
    rwa [show (3 * (55997 + 157464 * k) + 1) / 2 = 83996 + 236196 * k by omega] at h
  have step2 : P (83996 + 236196 * k) ↔ P (41998 + 118098 * k) := by
    have h := (labelH hp (83996 + 236196 * k) (by omega)).symm
    rwa [show (83996 + 236196 * k) / 2 = 41998 + 118098 * k by omega] at h
  have step3 : P (41998 + 118098 * k) ↔ P (20999 + 59049 * k) := by
    have h := (labelH hp (41998 + 118098 * k) (by omega)).symm
    rwa [show (41998 + 118098 * k) / 2 = 20999 + 59049 * k by omega] at h
  have step4 : P (20999 + 59049 * k) ↔ P (13999 + 39366 * k) := by
    have h := (labelP hp (20999 + 59049 * k) (by omega)).symm
    rwa [show (2 * (20999 + 59049 * k) - 1) / 3 = 13999 + 39366 * k by omega] at h
  have step5 : P (13999 + 39366 * k) ↔ P (27998 + 78732 * k) := by
    have h := (labelD hp (13999 + 39366 * k)).symm
    rwa [show 2 * (13999 + 39366 * k) = 27998 + 78732 * k by omega] at h
  have step6 : P (27998 + 78732 * k) ↔ P (18665 + 52488 * k) := by
    have h := (labelP hp (27998 + 78732 * k) (by omega)).symm
    rwa [show (2 * (27998 + 78732 * k) - 1) / 3 = 18665 + 52488 * k by omega] at h
  have step7 : P (18665 + 52488 * k) ↔ P (37330 + 104976 * k) := by
    have h := (labelD hp (18665 + 52488 * k)).symm
    rwa [show 2 * (18665 + 52488 * k) = 37330 + 104976 * k by omega] at h
  have step8 : P (37330 + 104976 * k) ↔ P (74660 + 209952 * k) := by
    have h := (labelD hp (37330 + 104976 * k)).symm
    rwa [show 2 * (37330 + 104976 * k) = 74660 + 209952 * k by omega] at h
  have step9 : P (74660 + 209952 * k) ↔ P (149320 + 419904 * k) := by
    have h := (labelD hp (74660 + 209952 * k)).symm
    rwa [show 2 * (74660 + 209952 * k) = 149320 + 419904 * k by omega] at h
  have step10 : P (149320 + 419904 * k) ↔ P (298640 + 839808 * k) := by
    have h := (labelD hp (149320 + 419904 * k)).symm
    rwa [show 2 * (149320 + 419904 * k) = 298640 + 839808 * k by omega] at h
  have step11 : P (298640 + 839808 * k) ↔ P (199093 + 559872 * k) := by
    have h := (labelP hp (298640 + 839808 * k) (by omega)).symm
    rwa [show (2 * (298640 + 839808 * k) - 1) / 3 = 199093 + 559872 * k by omega] at h
  have step12 : P (199093 + 559872 * k) ↔ P (398186 + 1119744 * k) := by
    have h := (labelD hp (199093 + 559872 * k)).symm
    rwa [show 2 * (199093 + 559872 * k) = 398186 + 1119744 * k by omega] at h
  have step13 : P (398186 + 1119744 * k) ↔ P (265457 + 746496 * k) := by
    have h := (labelP hp (398186 + 1119744 * k) (by omega)).symm
    rwa [show (2 * (398186 + 1119744 * k) - 1) / 3 = 265457 + 746496 * k by omega] at h
  have step14 : P (265457 + 746496 * k) ↔ P (176971 + 497664 * k) := by
    have h := (labelP hp (265457 + 746496 * k) (by omega)).symm
    rwa [show (2 * (265457 + 746496 * k) - 1) / 3 = 176971 + 497664 * k by omega] at h
  have step15 : P (176971 + 497664 * k) ↔ P (353942 + 995328 * k) := by
    have h := (labelD hp (176971 + 497664 * k)).symm
    rwa [show 2 * (176971 + 497664 * k) = 353942 + 995328 * k by omega] at h
  have step16 : P (353942 + 995328 * k) ↔ P (235961 + 663552 * k) := by
    have h := (labelP hp (353942 + 995328 * k) (by omega)).symm
    rwa [show (2 * (353942 + 995328 * k) - 1) / 3 = 235961 + 663552 * k by omega] at h
  exact ((((((((((((((((step0.trans step1).trans step2).trans step3).trans step4).trans step5).trans step6).trans step7).trans step8).trans step9).trans step10).trans step11).trans step12).trans step13).trans step14).trans step15).trans step16)

/-- Arm 2, uniform on `j = 64k + 0`: word `HOOOHHPDPDDPDDDPDPPDP` transports
`4526 + 6561 * (64 * k + 0)` to `28601 + 41472 * (64 * k + 0)`. -/
theorem arm2_word_0mod64 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    (k : ℕ) :
    P (4526 + 6561 * (64 * k + 0)) ↔ P (28601 + 41472 * (64 * k + 0)) := by
  have h1 : 4526 + 6561 * (64 * k + 0) = 4526 + 419904 * k := by omega
  have h2 : 28601 + 41472 * (64 * k + 0) = 28601 + 2654208 * k := by omega
  rw [h1, h2]
  have step0 : P (4526 + 419904 * k) ↔ P (2263 + 209952 * k) := by
    have h := (labelH hp (4526 + 419904 * k) (by omega)).symm
    rwa [show (4526 + 419904 * k) / 2 = 2263 + 209952 * k by omega] at h
  have step1 : P (2263 + 209952 * k) ↔ P (3395 + 314928 * k) := by
    have h := (labelO hp (2263 + 209952 * k) (by omega)).symm
    rwa [show (3 * (2263 + 209952 * k) + 1) / 2 = 3395 + 314928 * k by omega] at h
  have step2 : P (3395 + 314928 * k) ↔ P (5093 + 472392 * k) := by
    have h := (labelO hp (3395 + 314928 * k) (by omega)).symm
    rwa [show (3 * (3395 + 314928 * k) + 1) / 2 = 5093 + 472392 * k by omega] at h
  have step3 : P (5093 + 472392 * k) ↔ P (7640 + 708588 * k) := by
    have h := (labelO hp (5093 + 472392 * k) (by omega)).symm
    rwa [show (3 * (5093 + 472392 * k) + 1) / 2 = 7640 + 708588 * k by omega] at h
  have step4 : P (7640 + 708588 * k) ↔ P (3820 + 354294 * k) := by
    have h := (labelH hp (7640 + 708588 * k) (by omega)).symm
    rwa [show (7640 + 708588 * k) / 2 = 3820 + 354294 * k by omega] at h
  have step5 : P (3820 + 354294 * k) ↔ P (1910 + 177147 * k) := by
    have h := (labelH hp (3820 + 354294 * k) (by omega)).symm
    rwa [show (3820 + 354294 * k) / 2 = 1910 + 177147 * k by omega] at h
  have step6 : P (1910 + 177147 * k) ↔ P (1273 + 118098 * k) := by
    have h := (labelP hp (1910 + 177147 * k) (by omega)).symm
    rwa [show (2 * (1910 + 177147 * k) - 1) / 3 = 1273 + 118098 * k by omega] at h
  have step7 : P (1273 + 118098 * k) ↔ P (2546 + 236196 * k) := by
    have h := (labelD hp (1273 + 118098 * k)).symm
    rwa [show 2 * (1273 + 118098 * k) = 2546 + 236196 * k by omega] at h
  have step8 : P (2546 + 236196 * k) ↔ P (1697 + 157464 * k) := by
    have h := (labelP hp (2546 + 236196 * k) (by omega)).symm
    rwa [show (2 * (2546 + 236196 * k) - 1) / 3 = 1697 + 157464 * k by omega] at h
  have step9 : P (1697 + 157464 * k) ↔ P (3394 + 314928 * k) := by
    have h := (labelD hp (1697 + 157464 * k)).symm
    rwa [show 2 * (1697 + 157464 * k) = 3394 + 314928 * k by omega] at h
  have step10 : P (3394 + 314928 * k) ↔ P (6788 + 629856 * k) := by
    have h := (labelD hp (3394 + 314928 * k)).symm
    rwa [show 2 * (3394 + 314928 * k) = 6788 + 629856 * k by omega] at h
  have step11 : P (6788 + 629856 * k) ↔ P (4525 + 419904 * k) := by
    have h := (labelP hp (6788 + 629856 * k) (by omega)).symm
    rwa [show (2 * (6788 + 629856 * k) - 1) / 3 = 4525 + 419904 * k by omega] at h
  have step12 : P (4525 + 419904 * k) ↔ P (9050 + 839808 * k) := by
    have h := (labelD hp (4525 + 419904 * k)).symm
    rwa [show 2 * (4525 + 419904 * k) = 9050 + 839808 * k by omega] at h
  have step13 : P (9050 + 839808 * k) ↔ P (18100 + 1679616 * k) := by
    have h := (labelD hp (9050 + 839808 * k)).symm
    rwa [show 2 * (9050 + 839808 * k) = 18100 + 1679616 * k by omega] at h
  have step14 : P (18100 + 1679616 * k) ↔ P (36200 + 3359232 * k) := by
    have h := (labelD hp (18100 + 1679616 * k)).symm
    rwa [show 2 * (18100 + 1679616 * k) = 36200 + 3359232 * k by omega] at h
  have step15 : P (36200 + 3359232 * k) ↔ P (24133 + 2239488 * k) := by
    have h := (labelP hp (36200 + 3359232 * k) (by omega)).symm
    rwa [show (2 * (36200 + 3359232 * k) - 1) / 3 = 24133 + 2239488 * k by omega] at h
  have step16 : P (24133 + 2239488 * k) ↔ P (48266 + 4478976 * k) := by
    have h := (labelD hp (24133 + 2239488 * k)).symm
    rwa [show 2 * (24133 + 2239488 * k) = 48266 + 4478976 * k by omega] at h
  have step17 : P (48266 + 4478976 * k) ↔ P (32177 + 2985984 * k) := by
    have h := (labelP hp (48266 + 4478976 * k) (by omega)).symm
    rwa [show (2 * (48266 + 4478976 * k) - 1) / 3 = 32177 + 2985984 * k by omega] at h
  have step18 : P (32177 + 2985984 * k) ↔ P (21451 + 1990656 * k) := by
    have h := (labelP hp (32177 + 2985984 * k) (by omega)).symm
    rwa [show (2 * (32177 + 2985984 * k) - 1) / 3 = 21451 + 1990656 * k by omega] at h
  have step19 : P (21451 + 1990656 * k) ↔ P (42902 + 3981312 * k) := by
    have h := (labelD hp (21451 + 1990656 * k)).symm
    rwa [show 2 * (21451 + 1990656 * k) = 42902 + 3981312 * k by omega] at h
  have step20 : P (42902 + 3981312 * k) ↔ P (28601 + 2654208 * k) := by
    have h := (labelP hp (42902 + 3981312 * k) (by omega)).symm
    rwa [show (2 * (42902 + 3981312 * k) - 1) / 3 = 28601 + 2654208 * k by omega] at h
  exact ((((((((((((((((((((step0.trans step1).trans step2).trans step3).trans step4).trans step5).trans step6).trans step7).trans step8).trans step9).trans step10).trans step11).trans step12).trans step13).trans step14).trans step15).trans step16).trans step17).trans step18).trans step19).trans step20)

/-- Arm 2, uniform on `j = 64k + 1`: word `OOOOHHPDPPPDDDDPDPPDP` transports
`4526 + 6561 * (64 * k + 1)` to `28601 + 41472 * (64 * k + 1)`. -/
theorem arm2_word_1mod64 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    (k : ℕ) :
    P (4526 + 6561 * (64 * k + 1)) ↔ P (28601 + 41472 * (64 * k + 1)) := by
  have h1 : 4526 + 6561 * (64 * k + 1) = 11087 + 419904 * k := by omega
  have h2 : 28601 + 41472 * (64 * k + 1) = 70073 + 2654208 * k := by omega
  rw [h1, h2]
  have step0 : P (11087 + 419904 * k) ↔ P (16631 + 629856 * k) := by
    have h := (labelO hp (11087 + 419904 * k) (by omega)).symm
    rwa [show (3 * (11087 + 419904 * k) + 1) / 2 = 16631 + 629856 * k by omega] at h
  have step1 : P (16631 + 629856 * k) ↔ P (24947 + 944784 * k) := by
    have h := (labelO hp (16631 + 629856 * k) (by omega)).symm
    rwa [show (3 * (16631 + 629856 * k) + 1) / 2 = 24947 + 944784 * k by omega] at h
  have step2 : P (24947 + 944784 * k) ↔ P (37421 + 1417176 * k) := by
    have h := (labelO hp (24947 + 944784 * k) (by omega)).symm
    rwa [show (3 * (24947 + 944784 * k) + 1) / 2 = 37421 + 1417176 * k by omega] at h
  have step3 : P (37421 + 1417176 * k) ↔ P (56132 + 2125764 * k) := by
    have h := (labelO hp (37421 + 1417176 * k) (by omega)).symm
    rwa [show (3 * (37421 + 1417176 * k) + 1) / 2 = 56132 + 2125764 * k by omega] at h
  have step4 : P (56132 + 2125764 * k) ↔ P (28066 + 1062882 * k) := by
    have h := (labelH hp (56132 + 2125764 * k) (by omega)).symm
    rwa [show (56132 + 2125764 * k) / 2 = 28066 + 1062882 * k by omega] at h
  have step5 : P (28066 + 1062882 * k) ↔ P (14033 + 531441 * k) := by
    have h := (labelH hp (28066 + 1062882 * k) (by omega)).symm
    rwa [show (28066 + 1062882 * k) / 2 = 14033 + 531441 * k by omega] at h
  have step6 : P (14033 + 531441 * k) ↔ P (9355 + 354294 * k) := by
    have h := (labelP hp (14033 + 531441 * k) (by omega)).symm
    rwa [show (2 * (14033 + 531441 * k) - 1) / 3 = 9355 + 354294 * k by omega] at h
  have step7 : P (9355 + 354294 * k) ↔ P (18710 + 708588 * k) := by
    have h := (labelD hp (9355 + 354294 * k)).symm
    rwa [show 2 * (9355 + 354294 * k) = 18710 + 708588 * k by omega] at h
  have step8 : P (18710 + 708588 * k) ↔ P (12473 + 472392 * k) := by
    have h := (labelP hp (18710 + 708588 * k) (by omega)).symm
    rwa [show (2 * (18710 + 708588 * k) - 1) / 3 = 12473 + 472392 * k by omega] at h
  have step9 : P (12473 + 472392 * k) ↔ P (8315 + 314928 * k) := by
    have h := (labelP hp (12473 + 472392 * k) (by omega)).symm
    rwa [show (2 * (12473 + 472392 * k) - 1) / 3 = 8315 + 314928 * k by omega] at h
  have step10 : P (8315 + 314928 * k) ↔ P (5543 + 209952 * k) := by
    have h := (labelP hp (8315 + 314928 * k) (by omega)).symm
    rwa [show (2 * (8315 + 314928 * k) - 1) / 3 = 5543 + 209952 * k by omega] at h
  have step11 : P (5543 + 209952 * k) ↔ P (11086 + 419904 * k) := by
    have h := (labelD hp (5543 + 209952 * k)).symm
    rwa [show 2 * (5543 + 209952 * k) = 11086 + 419904 * k by omega] at h
  have step12 : P (11086 + 419904 * k) ↔ P (22172 + 839808 * k) := by
    have h := (labelD hp (11086 + 419904 * k)).symm
    rwa [show 2 * (11086 + 419904 * k) = 22172 + 839808 * k by omega] at h
  have step13 : P (22172 + 839808 * k) ↔ P (44344 + 1679616 * k) := by
    have h := (labelD hp (22172 + 839808 * k)).symm
    rwa [show 2 * (22172 + 839808 * k) = 44344 + 1679616 * k by omega] at h
  have step14 : P (44344 + 1679616 * k) ↔ P (88688 + 3359232 * k) := by
    have h := (labelD hp (44344 + 1679616 * k)).symm
    rwa [show 2 * (44344 + 1679616 * k) = 88688 + 3359232 * k by omega] at h
  have step15 : P (88688 + 3359232 * k) ↔ P (59125 + 2239488 * k) := by
    have h := (labelP hp (88688 + 3359232 * k) (by omega)).symm
    rwa [show (2 * (88688 + 3359232 * k) - 1) / 3 = 59125 + 2239488 * k by omega] at h
  have step16 : P (59125 + 2239488 * k) ↔ P (118250 + 4478976 * k) := by
    have h := (labelD hp (59125 + 2239488 * k)).symm
    rwa [show 2 * (59125 + 2239488 * k) = 118250 + 4478976 * k by omega] at h
  have step17 : P (118250 + 4478976 * k) ↔ P (78833 + 2985984 * k) := by
    have h := (labelP hp (118250 + 4478976 * k) (by omega)).symm
    rwa [show (2 * (118250 + 4478976 * k) - 1) / 3 = 78833 + 2985984 * k by omega] at h
  have step18 : P (78833 + 2985984 * k) ↔ P (52555 + 1990656 * k) := by
    have h := (labelP hp (78833 + 2985984 * k) (by omega)).symm
    rwa [show (2 * (78833 + 2985984 * k) - 1) / 3 = 52555 + 1990656 * k by omega] at h
  have step19 : P (52555 + 1990656 * k) ↔ P (105110 + 3981312 * k) := by
    have h := (labelD hp (52555 + 1990656 * k)).symm
    rwa [show 2 * (52555 + 1990656 * k) = 105110 + 3981312 * k by omega] at h
  have step20 : P (105110 + 3981312 * k) ↔ P (70073 + 2654208 * k) := by
    have h := (labelP hp (105110 + 3981312 * k) (by omega)).symm
    rwa [show (2 * (105110 + 3981312 * k) - 1) / 3 = 70073 + 2654208 * k by omega] at h
  exact ((((((((((((((((((((step0.trans step1).trans step2).trans step3).trans step4).trans step5).trans step6).trans step7).trans step8).trans step9).trans step10).trans step11).trans step12).trans step13).trans step14).trans step15).trans step16).trans step17).trans step18).trans step19).trans step20)

/-- Arm 2, uniform on `j = 128k + 4`: word `HOHOOHHPDDDPDPDDDPDPPDP` transports
`4526 + 6561 * (128 * k + 4)` to `28601 + 41472 * (128 * k + 4)`. -/
theorem arm2_word_4mod128 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    (k : ℕ) :
    P (4526 + 6561 * (128 * k + 4)) ↔ P (28601 + 41472 * (128 * k + 4)) := by
  have h1 : 4526 + 6561 * (128 * k + 4) = 30770 + 839808 * k := by omega
  have h2 : 28601 + 41472 * (128 * k + 4) = 194489 + 5308416 * k := by omega
  rw [h1, h2]
  have step0 : P (30770 + 839808 * k) ↔ P (15385 + 419904 * k) := by
    have h := (labelH hp (30770 + 839808 * k) (by omega)).symm
    rwa [show (30770 + 839808 * k) / 2 = 15385 + 419904 * k by omega] at h
  have step1 : P (15385 + 419904 * k) ↔ P (23078 + 629856 * k) := by
    have h := (labelO hp (15385 + 419904 * k) (by omega)).symm
    rwa [show (3 * (15385 + 419904 * k) + 1) / 2 = 23078 + 629856 * k by omega] at h
  have step2 : P (23078 + 629856 * k) ↔ P (11539 + 314928 * k) := by
    have h := (labelH hp (23078 + 629856 * k) (by omega)).symm
    rwa [show (23078 + 629856 * k) / 2 = 11539 + 314928 * k by omega] at h
  have step3 : P (11539 + 314928 * k) ↔ P (17309 + 472392 * k) := by
    have h := (labelO hp (11539 + 314928 * k) (by omega)).symm
    rwa [show (3 * (11539 + 314928 * k) + 1) / 2 = 17309 + 472392 * k by omega] at h
  have step4 : P (17309 + 472392 * k) ↔ P (25964 + 708588 * k) := by
    have h := (labelO hp (17309 + 472392 * k) (by omega)).symm
    rwa [show (3 * (17309 + 472392 * k) + 1) / 2 = 25964 + 708588 * k by omega] at h
  have step5 : P (25964 + 708588 * k) ↔ P (12982 + 354294 * k) := by
    have h := (labelH hp (25964 + 708588 * k) (by omega)).symm
    rwa [show (25964 + 708588 * k) / 2 = 12982 + 354294 * k by omega] at h
  have step6 : P (12982 + 354294 * k) ↔ P (6491 + 177147 * k) := by
    have h := (labelH hp (12982 + 354294 * k) (by omega)).symm
    rwa [show (12982 + 354294 * k) / 2 = 6491 + 177147 * k by omega] at h
  have step7 : P (6491 + 177147 * k) ↔ P (4327 + 118098 * k) := by
    have h := (labelP hp (6491 + 177147 * k) (by omega)).symm
    rwa [show (2 * (6491 + 177147 * k) - 1) / 3 = 4327 + 118098 * k by omega] at h
  have step8 : P (4327 + 118098 * k) ↔ P (8654 + 236196 * k) := by
    have h := (labelD hp (4327 + 118098 * k)).symm
    rwa [show 2 * (4327 + 118098 * k) = 8654 + 236196 * k by omega] at h
  have step9 : P (8654 + 236196 * k) ↔ P (17308 + 472392 * k) := by
    have h := (labelD hp (8654 + 236196 * k)).symm
    rwa [show 2 * (8654 + 236196 * k) = 17308 + 472392 * k by omega] at h
  have step10 : P (17308 + 472392 * k) ↔ P (34616 + 944784 * k) := by
    have h := (labelD hp (17308 + 472392 * k)).symm
    rwa [show 2 * (17308 + 472392 * k) = 34616 + 944784 * k by omega] at h
  have step11 : P (34616 + 944784 * k) ↔ P (23077 + 629856 * k) := by
    have h := (labelP hp (34616 + 944784 * k) (by omega)).symm
    rwa [show (2 * (34616 + 944784 * k) - 1) / 3 = 23077 + 629856 * k by omega] at h
  have step12 : P (23077 + 629856 * k) ↔ P (46154 + 1259712 * k) := by
    have h := (labelD hp (23077 + 629856 * k)).symm
    rwa [show 2 * (23077 + 629856 * k) = 46154 + 1259712 * k by omega] at h
  have step13 : P (46154 + 1259712 * k) ↔ P (30769 + 839808 * k) := by
    have h := (labelP hp (46154 + 1259712 * k) (by omega)).symm
    rwa [show (2 * (46154 + 1259712 * k) - 1) / 3 = 30769 + 839808 * k by omega] at h
  have step14 : P (30769 + 839808 * k) ↔ P (61538 + 1679616 * k) := by
    have h := (labelD hp (30769 + 839808 * k)).symm
    rwa [show 2 * (30769 + 839808 * k) = 61538 + 1679616 * k by omega] at h
  have step15 : P (61538 + 1679616 * k) ↔ P (123076 + 3359232 * k) := by
    have h := (labelD hp (61538 + 1679616 * k)).symm
    rwa [show 2 * (61538 + 1679616 * k) = 123076 + 3359232 * k by omega] at h
  have step16 : P (123076 + 3359232 * k) ↔ P (246152 + 6718464 * k) := by
    have h := (labelD hp (123076 + 3359232 * k)).symm
    rwa [show 2 * (123076 + 3359232 * k) = 246152 + 6718464 * k by omega] at h
  have step17 : P (246152 + 6718464 * k) ↔ P (164101 + 4478976 * k) := by
    have h := (labelP hp (246152 + 6718464 * k) (by omega)).symm
    rwa [show (2 * (246152 + 6718464 * k) - 1) / 3 = 164101 + 4478976 * k by omega] at h
  have step18 : P (164101 + 4478976 * k) ↔ P (328202 + 8957952 * k) := by
    have h := (labelD hp (164101 + 4478976 * k)).symm
    rwa [show 2 * (164101 + 4478976 * k) = 328202 + 8957952 * k by omega] at h
  have step19 : P (328202 + 8957952 * k) ↔ P (218801 + 5971968 * k) := by
    have h := (labelP hp (328202 + 8957952 * k) (by omega)).symm
    rwa [show (2 * (328202 + 8957952 * k) - 1) / 3 = 218801 + 5971968 * k by omega] at h
  have step20 : P (218801 + 5971968 * k) ↔ P (145867 + 3981312 * k) := by
    have h := (labelP hp (218801 + 5971968 * k) (by omega)).symm
    rwa [show (2 * (218801 + 5971968 * k) - 1) / 3 = 145867 + 3981312 * k by omega] at h
  have step21 : P (145867 + 3981312 * k) ↔ P (291734 + 7962624 * k) := by
    have h := (labelD hp (145867 + 3981312 * k)).symm
    rwa [show 2 * (145867 + 3981312 * k) = 291734 + 7962624 * k by omega] at h
  have step22 : P (291734 + 7962624 * k) ↔ P (194489 + 5308416 * k) := by
    have h := (labelP hp (291734 + 7962624 * k) (by omega)).symm
    rwa [show (2 * (291734 + 7962624 * k) - 1) / 3 = 194489 + 5308416 * k by omega] at h
  exact ((((((((((((((((((((((step0.trans step1).trans step2).trans step3).trans step4).trans step5).trans step6).trans step7).trans step8).trans step9).trans step10).trans step11).trans step12).trans step13).trans step14).trans step15).trans step16).trans step17).trans step18).trans step19).trans step20).trans step21).trans step22)

end PaidCerts

#print axioms PaidCerts.arm2_word_5mod16
#print axioms PaidCerts.arm2_word_0mod64
#print axioms PaidCerts.arm2_word_1mod64
#print axioms PaidCerts.arm2_word_4mod128
