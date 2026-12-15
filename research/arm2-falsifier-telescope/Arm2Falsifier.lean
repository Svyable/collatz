/-! # Arm-2 invariant falsifier: uniform words on `2 mod 8` and `3 mod 8` subclasses

The depth-<=35 census in `research/paid14-lemma-d-arm2` found no uniform
arm-2 word on any `j = 2 (mod 8)` or `j = 3 (mod 8)` subclass mod 512.
That absence is NOT an invariant: it was an artifact of the census caps
(`e2 >= -8`, `|B| <= 5*10^7`). Both words below excursion to
`E2 = v2(stride) < -8` (many halvings before recovery) and exceed the
`B` cap. Exact ball-refinement BFS (`arm2_ball_search.py`, 2-adic
validity ball x 3-adic validity ball, dominance + inverse-pair pruning)
finds, and this file Lean-certifies:

* `j = 2048k + 1706` (so `j = 2 (mod 8)`): word
  `HHHOOHHOOHHPDDDDDDDPPPDDDPDPPDP` (31 moves, `min E2 = -11`)
  transports arm 2 `4526 + 6561j` to the matching label
  `28601 + 41472j = 9B(j) - 1`, uniformly in `k`.
* `j = 512k + 227` (so `j = 3 (mod 8)`): word
  `OHOHHHHHODDPPPDDDDDDDPDPPDP` (27 moves, `min E2 = -9`)
  transports arm 2 to `9B(j) - 1`, uniformly in `k`.

Scope, exact: these are subclass words (density `1/2048` resp. `1/512`
in `j`; `1/256` of the `2 mod 8` class, `1/64` of the `3 mod 8`
class), not a uniform word on the whole `2/3 mod 8` classes (none of
length <= 85 for the full classes, computational BFS, see REPORT.md),
not neighbourhood cover, and `B(j) in S` remains per-instance.
`j = 17587 = 179 (mod 512)` is not in the `227 mod 512` subclass, so
its matching label remains open. Shortestness (27 / 31 among all
refinements) is computational (pruning soundness in REPORT.md);
the words themselves are Lean-checked here, core-only, standard
axioms, no axioms beyond standard, no native_decide. Step identities are pure
linear equations discharged by abstract `linD/H/O/P` helpers from
numeral `rfl` coefficient identities; division/mod side conditions
are discharged once, abstractly, in the `stepD/H/O/P` helpers, so no
`omega` call ever sees large coefficients, a division, or a modulus.
-/

namespace Arm2Falsifier

/-- Shortcut Collatz map, verbatim from `Collatz.Engine` / `PaidGlue`. -/
def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

theorem labelD {P : Nat → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    (x : Nat) : P (2 * x) ↔ P x := by
  have h : collatzStep (2 * x) = x := by
    unfold collatzStep
    simp
  have h2 := hp (2 * x)
  rw [h] at h2
  exact h2

theorem labelH {P : Nat → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    (x : Nat) (hx : x % 2 = 0) : P (x / 2) ↔ P x := by
  have h : collatzStep x = x / 2 := by
    unfold collatzStep
    simp [hx]
  rw [← h]
  exact (hp x).symm

theorem labelO {P : Nat → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    (x : Nat) (hx : x % 2 = 1) : P ((3 * x + 1) / 2) ↔ P x := by
  have h : collatzStep x = (3 * x + 1) / 2 := by
    unfold collatzStep
    simp [show ¬ x % 2 = 0 by omega]
  rw [← h]
  exact (hp x).symm

theorem labelP {P : Nat → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    (x : Nat) (hx : x % 3 = 2) : P ((2 * x - 1) / 3) ↔ P x := by
  have h : collatzStep ((2 * x - 1) / 3) = x := by
    unfold collatzStep
    simp [show ¬ ((2 * x - 1) / 3) % 2 = 0 by omega]
    omega
  have h2 := hp ((2 * x - 1) / 3)
  rw [h] at h2
  exact h2

/-- `D` step from a linear identity `z = 2x`. -/
theorem stepD {P : Nat → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    {x z : Nat} (h : z = 2 * x) : P x ↔ P z := by
  rw [h]
  exact (labelD hp x).symm

/-- `H` step from a linear identity `x = 2z` (parity is automatic). -/
theorem stepH {P : Nat → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    {x z : Nat} (h : x = 2 * z) : P x ↔ P z := by
  have h2 := (labelH hp x (by omega)).symm
  rwa [show x / 2 = z by omega] at h2

/-- `O` step from a linear identity `3x + 1 = 2z` (oddness is automatic). -/
theorem stepO {P : Nat → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    {x z : Nat} (h : 3 * x + 1 = 2 * z) : P x ↔ P z := by
  have h2 := (labelO hp x (by omega)).symm
  rwa [show (3 * x + 1) / 2 = z by omega] at h2

/-- `P` step from a linear identity `2x = 3z + 1` (`x = 2 (mod 3)` is automatic). -/
theorem stepP {P : Nat → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    {x z : Nat} (h : 2 * x = 3 * z + 1) : P x ↔ P z := by
  have h2 := (labelP hp x (by omega)).symm
  rwa [show (2 * x - 1) / 3 = z by omega] at h2

/-- Affine reparameterization identity, abstract (no large coefficients). -/
theorem linInit (c s m r k : Nat) :
    c + s * (m * k + r) = (c + s * r) + (s * m) * k := by
  rw [Nat.mul_add, Nat.mul_assoc]
  omega

theorem linH {b a b' a' k : Nat} (hb : b = 2 * b') (ha : a = 2 * a') :
    b + a * k = 2 * (b' + a' * k) := by
  rw [hb, ha, Nat.mul_add, Nat.mul_assoc]

theorem linD {b a b' a' k : Nat} (hb : b' = 2 * b) (ha : a' = 2 * a) :
    b' + a' * k = 2 * (b + a * k) := by
  rw [hb, ha, Nat.mul_add, Nat.mul_assoc]

theorem linO {b a b' a' k : Nat} (hb : 3 * b + 1 = 2 * b') (ha : 3 * a = 2 * a') :
    3 * (b + a * k) + 1 = 2 * (b' + a' * k) := by
  have h1 : 3 * (b + a * k) + 1 = (3 * b + 1) + (3 * a) * k := by
    rw [Nat.mul_add, Nat.mul_assoc]
    omega
  rw [h1, hb, ha, Nat.mul_add, Nat.mul_assoc]

theorem linP {b a b' a' k : Nat} (hb : 2 * b = 3 * b' + 1) (ha : 2 * a = 3 * a') :
    2 * (b + a * k) = 3 * (b' + a' * k) + 1 := by
  have h1 : 2 * (b + a * k) = 2 * b + (2 * a) * k := by
    rw [Nat.mul_add, Nat.mul_assoc]
  rw [h1, hb, ha, Nat.mul_add, Nat.mul_assoc]
  omega


/-- Arm 2, uniform on `j = 2048k + 1706` (`j ≡ 2 (mod 8)`): word `HHHOOHHOOHHPDDDDDDDPPPDDDPDPPDP`
(31 moves) transports `4526 + 6561 * (2048 * k + 1706)` to
`28601 + 41472 * (2048 * k + 1706)`. -/
theorem arm2_word_1706mod2048 {P : Nat → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    (k : Nat) :
    P (4526 + 6561 * (2048 * k + 1706)) ↔ P (28601 + 41472 * (2048 * k + 1706)) := by
  have h1 : 4526 + 6561 * (2048 * k + 1706) = 11197592 + 13436928 * k := by rw [linInit]
  have h2 : 28601 + 41472 * (2048 * k + 1706) = 70779833 + 84934656 * k := by rw [linInit]
  rw [h1, h2]
  have step0 : P (11197592 + 13436928 * k) ↔ P (5598796 + 6718464 * k) := stepH hp (linH (by rfl) (by rfl))
  have step1 : P (5598796 + 6718464 * k) ↔ P (2799398 + 3359232 * k) := stepH hp (linH (by rfl) (by rfl))
  have step2 : P (2799398 + 3359232 * k) ↔ P (1399699 + 1679616 * k) := stepH hp (linH (by rfl) (by rfl))
  have step3 : P (1399699 + 1679616 * k) ↔ P (2099549 + 2519424 * k) := stepO hp (linO (by rfl) (by rfl))
  have step4 : P (2099549 + 2519424 * k) ↔ P (3149324 + 3779136 * k) := stepO hp (linO (by rfl) (by rfl))
  have step5 : P (3149324 + 3779136 * k) ↔ P (1574662 + 1889568 * k) := stepH hp (linH (by rfl) (by rfl))
  have step6 : P (1574662 + 1889568 * k) ↔ P (787331 + 944784 * k) := stepH hp (linH (by rfl) (by rfl))
  have step7 : P (787331 + 944784 * k) ↔ P (1180997 + 1417176 * k) := stepO hp (linO (by rfl) (by rfl))
  have step8 : P (1180997 + 1417176 * k) ↔ P (1771496 + 2125764 * k) := stepO hp (linO (by rfl) (by rfl))
  have step9 : P (1771496 + 2125764 * k) ↔ P (885748 + 1062882 * k) := stepH hp (linH (by rfl) (by rfl))
  have step10 : P (885748 + 1062882 * k) ↔ P (442874 + 531441 * k) := stepH hp (linH (by rfl) (by rfl))
  have step11 : P (442874 + 531441 * k) ↔ P (295249 + 354294 * k) := stepP hp (linP (by rfl) (by rfl))
  have step12 : P (295249 + 354294 * k) ↔ P (590498 + 708588 * k) := stepD hp (linD (by rfl) (by rfl))
  have step13 : P (590498 + 708588 * k) ↔ P (1180996 + 1417176 * k) := stepD hp (linD (by rfl) (by rfl))
  have step14 : P (1180996 + 1417176 * k) ↔ P (2361992 + 2834352 * k) := stepD hp (linD (by rfl) (by rfl))
  have step15 : P (2361992 + 2834352 * k) ↔ P (4723984 + 5668704 * k) := stepD hp (linD (by rfl) (by rfl))
  have step16 : P (4723984 + 5668704 * k) ↔ P (9447968 + 11337408 * k) := stepD hp (linD (by rfl) (by rfl))
  have step17 : P (9447968 + 11337408 * k) ↔ P (18895936 + 22674816 * k) := stepD hp (linD (by rfl) (by rfl))
  have step18 : P (18895936 + 22674816 * k) ↔ P (37791872 + 45349632 * k) := stepD hp (linD (by rfl) (by rfl))
  have step19 : P (37791872 + 45349632 * k) ↔ P (25194581 + 30233088 * k) := stepP hp (linP (by rfl) (by rfl))
  have step20 : P (25194581 + 30233088 * k) ↔ P (16796387 + 20155392 * k) := stepP hp (linP (by rfl) (by rfl))
  have step21 : P (16796387 + 20155392 * k) ↔ P (11197591 + 13436928 * k) := stepP hp (linP (by rfl) (by rfl))
  have step22 : P (11197591 + 13436928 * k) ↔ P (22395182 + 26873856 * k) := stepD hp (linD (by rfl) (by rfl))
  have step23 : P (22395182 + 26873856 * k) ↔ P (44790364 + 53747712 * k) := stepD hp (linD (by rfl) (by rfl))
  have step24 : P (44790364 + 53747712 * k) ↔ P (89580728 + 107495424 * k) := stepD hp (linD (by rfl) (by rfl))
  have step25 : P (89580728 + 107495424 * k) ↔ P (59720485 + 71663616 * k) := stepP hp (linP (by rfl) (by rfl))
  have step26 : P (59720485 + 71663616 * k) ↔ P (119440970 + 143327232 * k) := stepD hp (linD (by rfl) (by rfl))
  have step27 : P (119440970 + 143327232 * k) ↔ P (79627313 + 95551488 * k) := stepP hp (linP (by rfl) (by rfl))
  have step28 : P (79627313 + 95551488 * k) ↔ P (53084875 + 63700992 * k) := stepP hp (linP (by rfl) (by rfl))
  have step29 : P (53084875 + 63700992 * k) ↔ P (106169750 + 127401984 * k) := stepD hp (linD (by rfl) (by rfl))
  have step30 : P (106169750 + 127401984 * k) ↔ P (70779833 + 84934656 * k) := stepP hp (linP (by rfl) (by rfl))
  exact ((((((((((((((((((((((((((((((step0.trans step1).trans step2).trans step3).trans step4).trans step5).trans step6).trans step7).trans step8).trans step9).trans step10).trans step11).trans step12).trans step13).trans step14).trans step15).trans step16).trans step17).trans step18).trans step19).trans step20).trans step21).trans step22).trans step23).trans step24).trans step25).trans step26).trans step27).trans step28).trans step29).trans step30)

/-- Arm 2, uniform on `j = 512k + 227` (`j ≡ 3 (mod 8)`): word `OHOHHHHHODDPPPDDDDDDDPDPPDP`
(27 moves) transports `4526 + 6561 * (512 * k + 227)` to
`28601 + 41472 * (512 * k + 227)`. -/
theorem arm2_word_227mod512 {P : Nat → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    (k : Nat) :
    P (4526 + 6561 * (512 * k + 227)) ↔ P (28601 + 41472 * (512 * k + 227)) := by
  have h1 : 4526 + 6561 * (512 * k + 227) = 1493873 + 3359232 * k := by rw [linInit]
  have h2 : 28601 + 41472 * (512 * k + 227) = 9442745 + 21233664 * k := by rw [linInit]
  rw [h1, h2]
  have step0 : P (1493873 + 3359232 * k) ↔ P (2240810 + 5038848 * k) := stepO hp (linO (by rfl) (by rfl))
  have step1 : P (2240810 + 5038848 * k) ↔ P (1120405 + 2519424 * k) := stepH hp (linH (by rfl) (by rfl))
  have step2 : P (1120405 + 2519424 * k) ↔ P (1680608 + 3779136 * k) := stepO hp (linO (by rfl) (by rfl))
  have step3 : P (1680608 + 3779136 * k) ↔ P (840304 + 1889568 * k) := stepH hp (linH (by rfl) (by rfl))
  have step4 : P (840304 + 1889568 * k) ↔ P (420152 + 944784 * k) := stepH hp (linH (by rfl) (by rfl))
  have step5 : P (420152 + 944784 * k) ↔ P (210076 + 472392 * k) := stepH hp (linH (by rfl) (by rfl))
  have step6 : P (210076 + 472392 * k) ↔ P (105038 + 236196 * k) := stepH hp (linH (by rfl) (by rfl))
  have step7 : P (105038 + 236196 * k) ↔ P (52519 + 118098 * k) := stepH hp (linH (by rfl) (by rfl))
  have step8 : P (52519 + 118098 * k) ↔ P (78779 + 177147 * k) := stepO hp (linO (by rfl) (by rfl))
  have step9 : P (78779 + 177147 * k) ↔ P (157558 + 354294 * k) := stepD hp (linD (by rfl) (by rfl))
  have step10 : P (157558 + 354294 * k) ↔ P (315116 + 708588 * k) := stepD hp (linD (by rfl) (by rfl))
  have step11 : P (315116 + 708588 * k) ↔ P (210077 + 472392 * k) := stepP hp (linP (by rfl) (by rfl))
  have step12 : P (210077 + 472392 * k) ↔ P (140051 + 314928 * k) := stepP hp (linP (by rfl) (by rfl))
  have step13 : P (140051 + 314928 * k) ↔ P (93367 + 209952 * k) := stepP hp (linP (by rfl) (by rfl))
  have step14 : P (93367 + 209952 * k) ↔ P (186734 + 419904 * k) := stepD hp (linD (by rfl) (by rfl))
  have step15 : P (186734 + 419904 * k) ↔ P (373468 + 839808 * k) := stepD hp (linD (by rfl) (by rfl))
  have step16 : P (373468 + 839808 * k) ↔ P (746936 + 1679616 * k) := stepD hp (linD (by rfl) (by rfl))
  have step17 : P (746936 + 1679616 * k) ↔ P (1493872 + 3359232 * k) := stepD hp (linD (by rfl) (by rfl))
  have step18 : P (1493872 + 3359232 * k) ↔ P (2987744 + 6718464 * k) := stepD hp (linD (by rfl) (by rfl))
  have step19 : P (2987744 + 6718464 * k) ↔ P (5975488 + 13436928 * k) := stepD hp (linD (by rfl) (by rfl))
  have step20 : P (5975488 + 13436928 * k) ↔ P (11950976 + 26873856 * k) := stepD hp (linD (by rfl) (by rfl))
  have step21 : P (11950976 + 26873856 * k) ↔ P (7967317 + 17915904 * k) := stepP hp (linP (by rfl) (by rfl))
  have step22 : P (7967317 + 17915904 * k) ↔ P (15934634 + 35831808 * k) := stepD hp (linD (by rfl) (by rfl))
  have step23 : P (15934634 + 35831808 * k) ↔ P (10623089 + 23887872 * k) := stepP hp (linP (by rfl) (by rfl))
  have step24 : P (10623089 + 23887872 * k) ↔ P (7082059 + 15925248 * k) := stepP hp (linP (by rfl) (by rfl))
  have step25 : P (7082059 + 15925248 * k) ↔ P (14164118 + 31850496 * k) := stepD hp (linD (by rfl) (by rfl))
  have step26 : P (14164118 + 31850496 * k) ↔ P (9442745 + 21233664 * k) := stepP hp (linP (by rfl) (by rfl))
  exact ((((((((((((((((((((((((((step0.trans step1).trans step2).trans step3).trans step4).trans step5).trans step6).trans step7).trans step8).trans step9).trans step10).trans step11).trans step12).trans step13).trans step14).trans step15).trans step16).trans step17).trans step18).trans step19).trans step20).trans step21).trans step22).trans step23).trans step24).trans step25).trans step26)

end Arm2Falsifier

#print axioms Arm2Falsifier.arm2_word_1706mod2048
#print axioms Arm2Falsifier.arm2_word_227mod512
