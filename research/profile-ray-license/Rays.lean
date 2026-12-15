/- Profile ray license: equal-clock theorem + primitive rays for every
   needed k % 32 class + first two survivor-covering rays.
   Core-only, no imports. Definitions copied verbatim in substance from
   Collatz.Engine (collatzStep), Collatz.PrincipiaAdjacent (Profile,
   Covered), research/b0-uniform-license/Obstruction.lean (CoveredAdj).
   Profile P k := P (10 + 144k) <-> P (89 + 1296k); for the adjacent
   family B = 3178 + 4608j, b0 = 298 + 432j, Q(b0) = Profile (2 + 3j),
   and CoveredAdj j + Profile (2 + 3j) gives Profile (22 + 32j)
   (merged profile_of_covered_and_small, not reproved here).
   A parity-uniform ray on k = r + 2^m * t is a single affine word on
   each side: T^a (10 + 144k) = T^b (89 + 1296k) as affine forms in t.
   ray_clock_eq: the common end coefficient C satisfies
   2^a * C = 144 * 2^m * 3^oL and 2^b * C = 1296 * 2^m * 3^oR
   (oL, oR = odd-step counts), hence a = b and oL = oR + 2: every
   parity-uniform Profile ray has EQUAL clock on both sides.
   No Collatz, Residual11, StepOn, or discharge claim. -/

def Function.iterate {α : Type} (f : α → α) : Nat → α → α
  | 0 => id
  | n + 1 => Function.iterate f n ∘ f

notation:max f "^[" n "]" => Function.iterate f n

theorem Function.iterate_succ_apply {α : Type} (f : α → α) (n : Nat) (x : α) :
    f^[n + 1] x = f^[n] (f x) := rfl

def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def Profile (P : Nat → Prop) (k : Nat) : Prop :=
  P (10 + 144 * k) ↔ P (89 + 1296 * k)

def CoveredAdj (j : Nat) : Prop :=
  j % 8 = 7 ∨
  j % 16 = 5 ∨
  j % 32 = 24 ∨
  j % 32 = 9 ∨
  j % 64 = 0 ∨
  j % 64 = 1 ∨
  j % 128 = 112 ∨
  j % 128 = 4 ∨
  j % 128 = 17 ∨
  j % 256 = 16 ∨
  j % 256 = 100 ∨
  j % 256 = 246 ∨
  j % 256 = 241

private theorem iterStep {n x y z : Nat}
    (h : collatzStep x = y) (h' : collatzStep^[n] y = z) :
    collatzStep^[n + 1] x = z := by
  rw [Function.iterate_succ_apply, h, h']

private theorem label {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    {n x y : Nat} (h : collatzStep^[n] x = y) : P x ↔ P y := by
  subst y
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (hp x).trans ih

theorem pow3_mod_two (x : Nat) : 3 ^ x % 2 = 1 := by
  induction x with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ]; omega

theorem pow3_inj {x y : Nat} (h : 3 ^ x = 3 ^ y) : x = y := by
  rcases Nat.lt_trichotomy x y with hlt | heq | hgt
  · have := Nat.pow_lt_pow_right (a := 3) (by omega) hlt; omega
  · exact heq
  · have := Nat.pow_lt_pow_right (a := 3) (by omega) hgt; omega

theorem pow2_mul_pow3_inj : ∀ {b a x y : Nat},
    2 ^ b * 3 ^ x = 2 ^ a * 3 ^ y → b = a ∧ x = y := by
  intro b
  induction b with
  | zero =>
    intro a x y h
    cases a with
    | zero =>
      simp only [Nat.pow_zero, Nat.one_mul] at h
      exact ⟨rfl, pow3_inj h⟩
    | succ a =>
      have h2 : 2 ^ (a + 1) * 3 ^ y = 2 * (2 ^ a * 3 ^ y) := by
        rw [Nat.pow_succ]; ac_rfl
      rw [h2] at h
      have hodd := pow3_mod_two x
      simp only [Nat.pow_zero, Nat.one_mul] at h
      omega
  | succ b ih =>
    intro a x y h
    cases a with
    | zero =>
      have h2 : 2 ^ (b + 1) * 3 ^ x = 2 * (2 ^ b * 3 ^ x) := by
        rw [Nat.pow_succ]; ac_rfl
      rw [h2] at h
      have hodd := pow3_mod_two y
      simp only [Nat.pow_zero, Nat.one_mul] at h
      omega
    | succ a =>
      have h2 : 2 ^ (b + 1) * 3 ^ x = 2 * (2 ^ b * 3 ^ x) := by
        rw [Nat.pow_succ]; ac_rfl
      have h3 : 2 ^ (a + 1) * 3 ^ y = 2 * (2 ^ a * 3 ^ y) := by
        rw [Nat.pow_succ]; ac_rfl
      rw [h2, h3] at h
      have h' := Nat.mul_left_cancel (by omega : 0 < 2) h
      obtain ⟨hba, hxy⟩ := ih h'
      exact ⟨by omega, hxy⟩

theorem ray_clock_eq {a b m oL oR C : Nat}
    (hL : 2 ^ a * C = 144 * 2 ^ m * 3 ^ oL)
    (hR : 2 ^ b * C = 1296 * 2 ^ m * 3 ^ oR) :
    a = b ∧ oL = oR + 2 := by
  have hcross : (2 ^ b * 3 ^ oL) * (144 * 2 ^ m)
      = (2 ^ a * 3 ^ (oR + 2)) * (144 * 2 ^ m) := by
    have e1 : (2 ^ b * 3 ^ oL) * (144 * 2 ^ m) = 2 ^ b * (2 ^ a * C) := by
      rw [hL]; ac_rfl
    have e2 : (2 ^ a * 3 ^ (oR + 2)) * (144 * 2 ^ m) = 2 ^ a * (2 ^ b * C) := by
      have h9 : 3 ^ (oR + 2) = 9 * 3 ^ oR := by
        rw [Nat.pow_add]; omega
      calc (2 ^ a * 3 ^ (oR + 2)) * (144 * 2 ^ m)
          = (9 * 144) * (2 ^ a * 2 ^ m * 3 ^ oR) := by rw [h9]; ac_rfl
        _ = 1296 * (2 ^ a * 2 ^ m * 3 ^ oR) := by omega
        _ = 2 ^ a * (1296 * 2 ^ m * 3 ^ oR) := by ac_rfl
        _ = 2 ^ a * (2 ^ b * C) := by rw [← hR]
    rw [e1, e2]; ac_rfl
  have hpos : 0 < 144 * 2 ^ m :=
    Nat.mul_pos (by omega) (Nat.pow_pos (show 0 < 2 by omega))
  have h := Nat.mul_right_cancel hpos hcross
  obtain ⟨hba, hxy⟩ := pow2_mul_pow3_inj h
  exact ⟨hba.symm, hxy⟩

/-- Primitive ray: k = 18241 + 65536*t (k % 32 = 1), clock a = 20, odd counts 8/6. -/

theorem ray_res1_left (t : Nat) :
    collatzStep^[20] (2626714 + 9437184 * t) = 16436 + 59049 * t :=
    iterStep (by unfold collatzStep; split <;> omega : collatzStep (2626714 + 9437184 * t) = 1313357 + 4718592 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1313357 + 4718592 * t) = 1970036 + 7077888 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1970036 + 7077888 * t) = 985018 + 3538944 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (985018 + 3538944 * t) = 492509 + 1769472 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (492509 + 1769472 * t) = 738764 + 2654208 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (738764 + 2654208 * t) = 369382 + 1327104 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (369382 + 1327104 * t) = 184691 + 663552 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (184691 + 663552 * t) = 277037 + 995328 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (277037 + 995328 * t) = 415556 + 1492992 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (415556 + 1492992 * t) = 207778 + 746496 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (207778 + 746496 * t) = 103889 + 373248 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (103889 + 373248 * t) = 155834 + 559872 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (155834 + 559872 * t) = 77917 + 279936 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (77917 + 279936 * t) = 116876 + 419904 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (116876 + 419904 * t) = 58438 + 209952 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (58438 + 209952 * t) = 29219 + 104976 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (29219 + 104976 * t) = 43829 + 157464 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (43829 + 157464 * t) = 65744 + 236196 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (65744 + 236196 * t) = 32872 + 118098 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (32872 + 118098 * t) = 16436 + 59049 * t) (rfl))))))))))))))))))))

theorem ray_res1_right (t : Nat) :
    collatzStep^[20] (23640425 + 84934656 * t) = 16436 + 59049 * t :=
    iterStep (by unfold collatzStep; split <;> omega : collatzStep (23640425 + 84934656 * t) = 35460638 + 127401984 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (35460638 + 127401984 * t) = 17730319 + 63700992 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (17730319 + 63700992 * t) = 26595479 + 95551488 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (26595479 + 95551488 * t) = 39893219 + 143327232 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (39893219 + 143327232 * t) = 59839829 + 214990848 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (59839829 + 214990848 * t) = 89759744 + 322486272 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (89759744 + 322486272 * t) = 44879872 + 161243136 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (44879872 + 161243136 * t) = 22439936 + 80621568 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (22439936 + 80621568 * t) = 11219968 + 40310784 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (11219968 + 40310784 * t) = 5609984 + 20155392 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (5609984 + 20155392 * t) = 2804992 + 10077696 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2804992 + 10077696 * t) = 1402496 + 5038848 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1402496 + 5038848 * t) = 701248 + 2519424 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (701248 + 2519424 * t) = 350624 + 1259712 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (350624 + 1259712 * t) = 175312 + 629856 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (175312 + 629856 * t) = 87656 + 314928 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (87656 + 314928 * t) = 43828 + 157464 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (43828 + 157464 * t) = 21914 + 78732 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (21914 + 78732 * t) = 10957 + 39366 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (10957 + 39366 * t) = 16436 + 59049 * t) (rfl))))))))))))))))))))

theorem profile_ray_res1 {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : Nat) :
    Profile P (18241 + 65536 * t) := by
  unfold Profile
  rw [show 10 + 144 * (18241 + 65536 * t) = 2626714 + 9437184 * t by omega,
      show 89 + 1296 * (18241 + 65536 * t) = 23640425 + 84934656 * t by omega]
  exact (label hp (ray_res1_left t)).trans (label hp (ray_res1_right t)).symm

/-- Primitive ray: k = 479682 + 524288*t (k % 32 = 2), clock a = 23, odd counts 10/8. -/

theorem ray_res2_left (t : Nat) :
    collatzStep^[23] (69074218 + 75497472 * t) = 486227 + 531441 * t :=
    iterStep (by unfold collatzStep; split <;> omega : collatzStep (69074218 + 75497472 * t) = 34537109 + 37748736 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (34537109 + 37748736 * t) = 51805664 + 56623104 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (51805664 + 56623104 * t) = 25902832 + 28311552 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (25902832 + 28311552 * t) = 12951416 + 14155776 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (12951416 + 14155776 * t) = 6475708 + 7077888 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (6475708 + 7077888 * t) = 3237854 + 3538944 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3237854 + 3538944 * t) = 1618927 + 1769472 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1618927 + 1769472 * t) = 2428391 + 2654208 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2428391 + 2654208 * t) = 3642587 + 3981312 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3642587 + 3981312 * t) = 5463881 + 5971968 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (5463881 + 5971968 * t) = 8195822 + 8957952 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (8195822 + 8957952 * t) = 4097911 + 4478976 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4097911 + 4478976 * t) = 6146867 + 6718464 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (6146867 + 6718464 * t) = 9220301 + 10077696 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (9220301 + 10077696 * t) = 13830452 + 15116544 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (13830452 + 15116544 * t) = 6915226 + 7558272 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (6915226 + 7558272 * t) = 3457613 + 3779136 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3457613 + 3779136 * t) = 5186420 + 5668704 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (5186420 + 5668704 * t) = 2593210 + 2834352 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2593210 + 2834352 * t) = 1296605 + 1417176 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1296605 + 1417176 * t) = 1944908 + 2125764 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1944908 + 2125764 * t) = 972454 + 1062882 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (972454 + 1062882 * t) = 486227 + 531441 * t) (rfl)))))))))))))))))))))))

theorem ray_res2_right (t : Nat) :
    collatzStep^[23] (621667961 + 679477248 * t) = 486227 + 531441 * t :=
    iterStep (by unfold collatzStep; split <;> omega : collatzStep (621667961 + 679477248 * t) = 932501942 + 1019215872 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (932501942 + 1019215872 * t) = 466250971 + 509607936 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (466250971 + 509607936 * t) = 699376457 + 764411904 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (699376457 + 764411904 * t) = 1049064686 + 1146617856 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1049064686 + 1146617856 * t) = 524532343 + 573308928 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (524532343 + 573308928 * t) = 786798515 + 859963392 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (786798515 + 859963392 * t) = 1180197773 + 1289945088 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1180197773 + 1289945088 * t) = 1770296660 + 1934917632 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1770296660 + 1934917632 * t) = 885148330 + 967458816 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (885148330 + 967458816 * t) = 442574165 + 483729408 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (442574165 + 483729408 * t) = 663861248 + 725594112 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (663861248 + 725594112 * t) = 331930624 + 362797056 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (331930624 + 362797056 * t) = 165965312 + 181398528 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (165965312 + 181398528 * t) = 82982656 + 90699264 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (82982656 + 90699264 * t) = 41491328 + 45349632 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (41491328 + 45349632 * t) = 20745664 + 22674816 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (20745664 + 22674816 * t) = 10372832 + 11337408 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (10372832 + 11337408 * t) = 5186416 + 5668704 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (5186416 + 5668704 * t) = 2593208 + 2834352 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2593208 + 2834352 * t) = 1296604 + 1417176 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1296604 + 1417176 * t) = 648302 + 708588 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (648302 + 708588 * t) = 324151 + 354294 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (324151 + 354294 * t) = 486227 + 531441 * t) (rfl)))))))))))))))))))))))

theorem profile_ray_res2 {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : Nat) :
    Profile P (479682 + 524288 * t) := by
  unfold Profile
  rw [show 10 + 144 * (479682 + 524288 * t) = 69074218 + 75497472 * t by omega,
      show 89 + 1296 * (479682 + 524288 * t) = 621667961 + 679477248 * t by omega]
  exact (label hp (ray_res2_left t)).trans (label hp (ray_res2_right t)).symm

/-- Primitive ray: k = 3332 + 32768*t (k % 32 = 4), clock a = 19, odd counts 8/6. -/

theorem ray_res4_left (t : Nat) :
    collatzStep^[19] (479818 + 4718592 * t) = 6005 + 59049 * t :=
    iterStep (by unfold collatzStep; split <;> omega : collatzStep (479818 + 4718592 * t) = 239909 + 2359296 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (239909 + 2359296 * t) = 359864 + 3538944 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (359864 + 3538944 * t) = 179932 + 1769472 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (179932 + 1769472 * t) = 89966 + 884736 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (89966 + 884736 * t) = 44983 + 442368 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (44983 + 442368 * t) = 67475 + 663552 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (67475 + 663552 * t) = 101213 + 995328 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (101213 + 995328 * t) = 151820 + 1492992 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (151820 + 1492992 * t) = 75910 + 746496 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (75910 + 746496 * t) = 37955 + 373248 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (37955 + 373248 * t) = 56933 + 559872 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (56933 + 559872 * t) = 85400 + 839808 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (85400 + 839808 * t) = 42700 + 419904 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (42700 + 419904 * t) = 21350 + 209952 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (21350 + 209952 * t) = 10675 + 104976 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (10675 + 104976 * t) = 16013 + 157464 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (16013 + 157464 * t) = 24020 + 236196 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (24020 + 236196 * t) = 12010 + 118098 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (12010 + 118098 * t) = 6005 + 59049 * t) (rfl)))))))))))))))))))

theorem ray_res4_right (t : Nat) :
    collatzStep^[19] (4318361 + 42467328 * t) = 6005 + 59049 * t :=
    iterStep (by unfold collatzStep; split <;> omega : collatzStep (4318361 + 42467328 * t) = 6477542 + 63700992 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (6477542 + 63700992 * t) = 3238771 + 31850496 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3238771 + 31850496 * t) = 4858157 + 47775744 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4858157 + 47775744 * t) = 7287236 + 71663616 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (7287236 + 71663616 * t) = 3643618 + 35831808 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3643618 + 35831808 * t) = 1821809 + 17915904 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1821809 + 17915904 * t) = 2732714 + 26873856 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2732714 + 26873856 * t) = 1366357 + 13436928 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1366357 + 13436928 * t) = 2049536 + 20155392 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2049536 + 20155392 * t) = 1024768 + 10077696 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1024768 + 10077696 * t) = 512384 + 5038848 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (512384 + 5038848 * t) = 256192 + 2519424 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (256192 + 2519424 * t) = 128096 + 1259712 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (128096 + 1259712 * t) = 64048 + 629856 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (64048 + 629856 * t) = 32024 + 314928 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (32024 + 314928 * t) = 16012 + 157464 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (16012 + 157464 * t) = 8006 + 78732 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (8006 + 78732 * t) = 4003 + 39366 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4003 + 39366 * t) = 6005 + 59049 * t) (rfl)))))))))))))))))))

theorem profile_ray_res4 {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : Nat) :
    Profile P (3332 + 32768 * t) := by
  unfold Profile
  rw [show 10 + 144 * (3332 + 32768 * t) = 479818 + 4718592 * t by omega,
      show 89 + 1296 * (3332 + 32768 * t) = 4318361 + 42467328 * t by omega]
  exact (label hp (ray_res4_left t)).trans (label hp (ray_res4_right t)).symm

/-- Primitive ray: k = 218949 + 262144*t (k % 32 = 5), clock a = 22, odd counts 10/8. -/

theorem ray_res5_left (t : Nat) :
    collatzStep^[22] (31528666 + 37748736 * t) = 443873 + 531441 * t :=
    iterStep (by unfold collatzStep; split <;> omega : collatzStep (31528666 + 37748736 * t) = 15764333 + 18874368 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (15764333 + 18874368 * t) = 23646500 + 28311552 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (23646500 + 28311552 * t) = 11823250 + 14155776 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (11823250 + 14155776 * t) = 5911625 + 7077888 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (5911625 + 7077888 * t) = 8867438 + 10616832 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (8867438 + 10616832 * t) = 4433719 + 5308416 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4433719 + 5308416 * t) = 6650579 + 7962624 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (6650579 + 7962624 * t) = 9975869 + 11943936 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (9975869 + 11943936 * t) = 14963804 + 17915904 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (14963804 + 17915904 * t) = 7481902 + 8957952 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (7481902 + 8957952 * t) = 3740951 + 4478976 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3740951 + 4478976 * t) = 5611427 + 6718464 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (5611427 + 6718464 * t) = 8417141 + 10077696 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (8417141 + 10077696 * t) = 12625712 + 15116544 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (12625712 + 15116544 * t) = 6312856 + 7558272 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (6312856 + 7558272 * t) = 3156428 + 3779136 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3156428 + 3779136 * t) = 1578214 + 1889568 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1578214 + 1889568 * t) = 789107 + 944784 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (789107 + 944784 * t) = 1183661 + 1417176 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1183661 + 1417176 * t) = 1775492 + 2125764 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1775492 + 2125764 * t) = 887746 + 1062882 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (887746 + 1062882 * t) = 443873 + 531441 * t) (rfl))))))))))))))))))))))

theorem ray_res5_right (t : Nat) :
    collatzStep^[22] (283757993 + 339738624 * t) = 443873 + 531441 * t :=
    iterStep (by unfold collatzStep; split <;> omega : collatzStep (283757993 + 339738624 * t) = 425636990 + 509607936 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (425636990 + 509607936 * t) = 212818495 + 254803968 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (212818495 + 254803968 * t) = 319227743 + 382205952 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (319227743 + 382205952 * t) = 478841615 + 573308928 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (478841615 + 573308928 * t) = 718262423 + 859963392 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (718262423 + 859963392 * t) = 1077393635 + 1289945088 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1077393635 + 1289945088 * t) = 1616090453 + 1934917632 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1616090453 + 1934917632 * t) = 2424135680 + 2902376448 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2424135680 + 2902376448 * t) = 1212067840 + 1451188224 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1212067840 + 1451188224 * t) = 606033920 + 725594112 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (606033920 + 725594112 * t) = 303016960 + 362797056 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (303016960 + 362797056 * t) = 151508480 + 181398528 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (151508480 + 181398528 * t) = 75754240 + 90699264 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (75754240 + 90699264 * t) = 37877120 + 45349632 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (37877120 + 45349632 * t) = 18938560 + 22674816 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (18938560 + 22674816 * t) = 9469280 + 11337408 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (9469280 + 11337408 * t) = 4734640 + 5668704 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4734640 + 5668704 * t) = 2367320 + 2834352 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2367320 + 2834352 * t) = 1183660 + 1417176 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1183660 + 1417176 * t) = 591830 + 708588 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (591830 + 708588 * t) = 295915 + 354294 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (295915 + 354294 * t) = 443873 + 531441 * t) (rfl))))))))))))))))))))))

theorem profile_ray_res5 {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : Nat) :
    Profile P (218949 + 262144 * t) := by
  unfold Profile
  rw [show 10 + 144 * (218949 + 262144 * t) = 31528666 + 37748736 * t by omega,
      show 89 + 1296 * (218949 + 262144 * t) = 283757993 + 339738624 * t by omega]
  exact (label hp (ray_res5_left t)).trans (label hp (ray_res5_right t)).symm

/-- Primitive ray: k = 546858 + 1048576*t (k % 32 = 10), clock a = 24, odd counts 9/7. -/

theorem ray_res10_left (t : Nat) :
    collatzStep^[24] (78747562 + 150994944 * t) = 92387 + 177147 * t :=
    iterStep (by unfold collatzStep; split <;> omega : collatzStep (78747562 + 150994944 * t) = 39373781 + 75497472 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (39373781 + 75497472 * t) = 59060672 + 113246208 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (59060672 + 113246208 * t) = 29530336 + 56623104 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (29530336 + 56623104 * t) = 14765168 + 28311552 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (14765168 + 28311552 * t) = 7382584 + 14155776 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (7382584 + 14155776 * t) = 3691292 + 7077888 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3691292 + 7077888 * t) = 1845646 + 3538944 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1845646 + 3538944 * t) = 922823 + 1769472 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (922823 + 1769472 * t) = 1384235 + 2654208 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1384235 + 2654208 * t) = 2076353 + 3981312 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2076353 + 3981312 * t) = 3114530 + 5971968 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3114530 + 5971968 * t) = 1557265 + 2985984 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1557265 + 2985984 * t) = 2335898 + 4478976 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2335898 + 4478976 * t) = 1167949 + 2239488 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1167949 + 2239488 * t) = 1751924 + 3359232 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1751924 + 3359232 * t) = 875962 + 1679616 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (875962 + 1679616 * t) = 437981 + 839808 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (437981 + 839808 * t) = 656972 + 1259712 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (656972 + 1259712 * t) = 328486 + 629856 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (328486 + 629856 * t) = 164243 + 314928 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (164243 + 314928 * t) = 246365 + 472392 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (246365 + 472392 * t) = 369548 + 708588 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (369548 + 708588 * t) = 184774 + 354294 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (184774 + 354294 * t) = 92387 + 177147 * t) (rfl))))))))))))))))))))))))

theorem ray_res10_right (t : Nat) :
    collatzStep^[24] (708728057 + 1358954496 * t) = 92387 + 177147 * t :=
    iterStep (by unfold collatzStep; split <;> omega : collatzStep (708728057 + 1358954496 * t) = 1063092086 + 2038431744 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1063092086 + 2038431744 * t) = 531546043 + 1019215872 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (531546043 + 1019215872 * t) = 797319065 + 1528823808 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (797319065 + 1528823808 * t) = 1195978598 + 2293235712 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1195978598 + 2293235712 * t) = 597989299 + 1146617856 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (597989299 + 1146617856 * t) = 896983949 + 1719926784 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (896983949 + 1719926784 * t) = 1345475924 + 2579890176 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1345475924 + 2579890176 * t) = 672737962 + 1289945088 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (672737962 + 1289945088 * t) = 336368981 + 644972544 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (336368981 + 644972544 * t) = 504553472 + 967458816 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (504553472 + 967458816 * t) = 252276736 + 483729408 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (252276736 + 483729408 * t) = 126138368 + 241864704 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (126138368 + 241864704 * t) = 63069184 + 120932352 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (63069184 + 120932352 * t) = 31534592 + 60466176 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (31534592 + 60466176 * t) = 15767296 + 30233088 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (15767296 + 30233088 * t) = 7883648 + 15116544 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (7883648 + 15116544 * t) = 3941824 + 7558272 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3941824 + 7558272 * t) = 1970912 + 3779136 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1970912 + 3779136 * t) = 985456 + 1889568 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (985456 + 1889568 * t) = 492728 + 944784 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (492728 + 944784 * t) = 246364 + 472392 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (246364 + 472392 * t) = 123182 + 236196 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (123182 + 236196 * t) = 61591 + 118098 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (61591 + 118098 * t) = 92387 + 177147 * t) (rfl))))))))))))))))))))))))

theorem profile_ray_res10 {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : Nat) :
    Profile P (546858 + 1048576 * t) := by
  unfold Profile
  rw [show 10 + 144 * (546858 + 1048576 * t) = 78747562 + 150994944 * t by omega,
      show 89 + 1296 * (546858 + 1048576 * t) = 708728057 + 1358954496 * t by omega]
  exact (label hp (ray_res10_left t)).trans (label hp (ray_res10_right t)).symm

/-- Primitive ray: k = 118414 + 131072*t (k % 32 = 14), clock a = 21, odd counts 9/7. -/

theorem ray_res14_left (t : Nat) :
    collatzStep^[21] (17051626 + 18874368 * t) = 160040 + 177147 * t :=
    iterStep (by unfold collatzStep; split <;> omega : collatzStep (17051626 + 18874368 * t) = 8525813 + 9437184 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (8525813 + 9437184 * t) = 12788720 + 14155776 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (12788720 + 14155776 * t) = 6394360 + 7077888 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (6394360 + 7077888 * t) = 3197180 + 3538944 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3197180 + 3538944 * t) = 1598590 + 1769472 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1598590 + 1769472 * t) = 799295 + 884736 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (799295 + 884736 * t) = 1198943 + 1327104 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1198943 + 1327104 * t) = 1798415 + 1990656 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1798415 + 1990656 * t) = 2697623 + 2985984 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2697623 + 2985984 * t) = 4046435 + 4478976 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4046435 + 4478976 * t) = 6069653 + 6718464 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (6069653 + 6718464 * t) = 9104480 + 10077696 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (9104480 + 10077696 * t) = 4552240 + 5038848 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4552240 + 5038848 * t) = 2276120 + 2519424 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2276120 + 2519424 * t) = 1138060 + 1259712 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1138060 + 1259712 * t) = 569030 + 629856 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (569030 + 629856 * t) = 284515 + 314928 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (284515 + 314928 * t) = 426773 + 472392 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (426773 + 472392 * t) = 640160 + 708588 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (640160 + 708588 * t) = 320080 + 354294 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (320080 + 354294 * t) = 160040 + 177147 * t) (rfl)))))))))))))))))))))

theorem ray_res14_right (t : Nat) :
    collatzStep^[21] (153464633 + 169869312 * t) = 160040 + 177147 * t :=
    iterStep (by unfold collatzStep; split <;> omega : collatzStep (153464633 + 169869312 * t) = 230196950 + 254803968 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (230196950 + 254803968 * t) = 115098475 + 127401984 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (115098475 + 127401984 * t) = 172647713 + 191102976 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (172647713 + 191102976 * t) = 258971570 + 286654464 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (258971570 + 286654464 * t) = 129485785 + 143327232 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (129485785 + 143327232 * t) = 194228678 + 214990848 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (194228678 + 214990848 * t) = 97114339 + 107495424 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (97114339 + 107495424 * t) = 145671509 + 161243136 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (145671509 + 161243136 * t) = 218507264 + 241864704 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (218507264 + 241864704 * t) = 109253632 + 120932352 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (109253632 + 120932352 * t) = 54626816 + 60466176 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (54626816 + 60466176 * t) = 27313408 + 30233088 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (27313408 + 30233088 * t) = 13656704 + 15116544 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (13656704 + 15116544 * t) = 6828352 + 7558272 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (6828352 + 7558272 * t) = 3414176 + 3779136 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3414176 + 3779136 * t) = 1707088 + 1889568 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1707088 + 1889568 * t) = 853544 + 944784 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (853544 + 944784 * t) = 426772 + 472392 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (426772 + 472392 * t) = 213386 + 236196 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (213386 + 236196 * t) = 106693 + 118098 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (106693 + 118098 * t) = 160040 + 177147 * t) (rfl)))))))))))))))))))))

theorem profile_ray_res14 {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : Nat) :
    Profile P (118414 + 131072 * t) := by
  unfold Profile
  rw [show 10 + 144 * (118414 + 131072 * t) = 17051626 + 18874368 * t by omega,
      show 89 + 1296 * (118414 + 131072 * t) = 153464633 + 169869312 * t by omega]
  exact (label hp (ray_res14_left t)).trans (label hp (ray_res14_right t)).symm

/-- Primitive ray: k = 126385 + 131072*t (k % 32 = 17), clock a = 21, odd counts 9/7. -/

theorem ray_res17_left (t : Nat) :
    collatzStep^[21] (18199450 + 18874368 * t) = 170813 + 177147 * t :=
    iterStep (by unfold collatzStep; split <;> omega : collatzStep (18199450 + 18874368 * t) = 9099725 + 9437184 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (9099725 + 9437184 * t) = 13649588 + 14155776 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (13649588 + 14155776 * t) = 6824794 + 7077888 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (6824794 + 7077888 * t) = 3412397 + 3538944 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3412397 + 3538944 * t) = 5118596 + 5308416 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (5118596 + 5308416 * t) = 2559298 + 2654208 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2559298 + 2654208 * t) = 1279649 + 1327104 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1279649 + 1327104 * t) = 1919474 + 1990656 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1919474 + 1990656 * t) = 959737 + 995328 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (959737 + 995328 * t) = 1439606 + 1492992 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1439606 + 1492992 * t) = 719803 + 746496 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (719803 + 746496 * t) = 1079705 + 1119744 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1079705 + 1119744 * t) = 1619558 + 1679616 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1619558 + 1679616 * t) = 809779 + 839808 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (809779 + 839808 * t) = 1214669 + 1259712 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1214669 + 1259712 * t) = 1822004 + 1889568 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1822004 + 1889568 * t) = 911002 + 944784 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (911002 + 944784 * t) = 455501 + 472392 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (455501 + 472392 * t) = 683252 + 708588 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (683252 + 708588 * t) = 341626 + 354294 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (341626 + 354294 * t) = 170813 + 177147 * t) (rfl)))))))))))))))))))))

theorem ray_res17_right (t : Nat) :
    collatzStep^[21] (163795049 + 169869312 * t) = 170813 + 177147 * t :=
    iterStep (by unfold collatzStep; split <;> omega : collatzStep (163795049 + 169869312 * t) = 245692574 + 254803968 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (245692574 + 254803968 * t) = 122846287 + 127401984 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (122846287 + 127401984 * t) = 184269431 + 191102976 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (184269431 + 191102976 * t) = 276404147 + 286654464 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (276404147 + 286654464 * t) = 414606221 + 429981696 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (414606221 + 429981696 * t) = 621909332 + 644972544 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (621909332 + 644972544 * t) = 310954666 + 322486272 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (310954666 + 322486272 * t) = 155477333 + 161243136 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (155477333 + 161243136 * t) = 233216000 + 241864704 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (233216000 + 241864704 * t) = 116608000 + 120932352 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (116608000 + 120932352 * t) = 58304000 + 60466176 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (58304000 + 60466176 * t) = 29152000 + 30233088 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (29152000 + 30233088 * t) = 14576000 + 15116544 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (14576000 + 15116544 * t) = 7288000 + 7558272 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (7288000 + 7558272 * t) = 3644000 + 3779136 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3644000 + 3779136 * t) = 1822000 + 1889568 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1822000 + 1889568 * t) = 911000 + 944784 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (911000 + 944784 * t) = 455500 + 472392 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (455500 + 472392 * t) = 227750 + 236196 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (227750 + 236196 * t) = 113875 + 118098 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (113875 + 118098 * t) = 170813 + 177147 * t) (rfl)))))))))))))))))))))

theorem profile_ray_res17 {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : Nat) :
    Profile P (126385 + 131072 * t) := by
  unfold Profile
  rw [show 10 + 144 * (126385 + 131072 * t) = 18199450 + 18874368 * t by omega,
      show 89 + 1296 * (126385 + 131072 * t) = 163795049 + 169869312 * t by omega]
  exact (label hp (ray_res17_left t)).trans (label hp (ray_res17_right t)).symm

/-- Primitive ray: k = 731442 + 8388608*t (k % 32 = 18), clock a = 27, odd counts 12/10. -/

theorem ray_res18_left (t : Nat) :
    collatzStep^[27] (105327658 + 1207959552 * t) = 417050 + 4782969 * t :=
    iterStep (by unfold collatzStep; split <;> omega : collatzStep (105327658 + 1207959552 * t) = 52663829 + 603979776 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (52663829 + 603979776 * t) = 78995744 + 905969664 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (78995744 + 905969664 * t) = 39497872 + 452984832 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (39497872 + 452984832 * t) = 19748936 + 226492416 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (19748936 + 226492416 * t) = 9874468 + 113246208 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (9874468 + 113246208 * t) = 4937234 + 56623104 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4937234 + 56623104 * t) = 2468617 + 28311552 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2468617 + 28311552 * t) = 3702926 + 42467328 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3702926 + 42467328 * t) = 1851463 + 21233664 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1851463 + 21233664 * t) = 2777195 + 31850496 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2777195 + 31850496 * t) = 4165793 + 47775744 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4165793 + 47775744 * t) = 6248690 + 71663616 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (6248690 + 71663616 * t) = 3124345 + 35831808 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3124345 + 35831808 * t) = 4686518 + 53747712 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4686518 + 53747712 * t) = 2343259 + 26873856 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2343259 + 26873856 * t) = 3514889 + 40310784 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3514889 + 40310784 * t) = 5272334 + 60466176 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (5272334 + 60466176 * t) = 2636167 + 30233088 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2636167 + 30233088 * t) = 3954251 + 45349632 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3954251 + 45349632 * t) = 5931377 + 68024448 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (5931377 + 68024448 * t) = 8897066 + 102036672 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (8897066 + 102036672 * t) = 4448533 + 51018336 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4448533 + 51018336 * t) = 6672800 + 76527504 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (6672800 + 76527504 * t) = 3336400 + 38263752 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3336400 + 38263752 * t) = 1668200 + 19131876 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1668200 + 19131876 * t) = 834100 + 9565938 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (834100 + 9565938 * t) = 417050 + 4782969 * t) (rfl)))))))))))))))))))))))))))

theorem ray_res18_right (t : Nat) :
    collatzStep^[27] (947948921 + 10871635968 * t) = 417050 + 4782969 * t :=
    iterStep (by unfold collatzStep; split <;> omega : collatzStep (947948921 + 10871635968 * t) = 1421923382 + 16307453952 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1421923382 + 16307453952 * t) = 710961691 + 8153726976 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (710961691 + 8153726976 * t) = 1066442537 + 12230590464 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1066442537 + 12230590464 * t) = 1599663806 + 18345885696 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1599663806 + 18345885696 * t) = 799831903 + 9172942848 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (799831903 + 9172942848 * t) = 1199747855 + 13759414272 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1199747855 + 13759414272 * t) = 1799621783 + 20639121408 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1799621783 + 20639121408 * t) = 2699432675 + 30958682112 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2699432675 + 30958682112 * t) = 4049149013 + 46438023168 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4049149013 + 46438023168 * t) = 6073723520 + 69657034752 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (6073723520 + 69657034752 * t) = 3036861760 + 34828517376 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3036861760 + 34828517376 * t) = 1518430880 + 17414258688 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1518430880 + 17414258688 * t) = 759215440 + 8707129344 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (759215440 + 8707129344 * t) = 379607720 + 4353564672 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (379607720 + 4353564672 * t) = 189803860 + 2176782336 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (189803860 + 2176782336 * t) = 94901930 + 1088391168 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (94901930 + 1088391168 * t) = 47450965 + 544195584 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (47450965 + 544195584 * t) = 71176448 + 816293376 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (71176448 + 816293376 * t) = 35588224 + 408146688 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (35588224 + 408146688 * t) = 17794112 + 204073344 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (17794112 + 204073344 * t) = 8897056 + 102036672 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (8897056 + 102036672 * t) = 4448528 + 51018336 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4448528 + 51018336 * t) = 2224264 + 25509168 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2224264 + 25509168 * t) = 1112132 + 12754584 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1112132 + 12754584 * t) = 556066 + 6377292 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (556066 + 6377292 * t) = 278033 + 3188646 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (278033 + 3188646 * t) = 417050 + 4782969 * t) (rfl)))))))))))))))))))))))))))

theorem profile_ray_res18 {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : Nat) :
    Profile P (731442 + 8388608 * t) := by
  unfold Profile
  rw [show 10 + 144 * (731442 + 8388608 * t) = 105327658 + 1207959552 * t by omega,
      show 89 + 1296 * (731442 + 8388608 * t) = 947948921 + 10871635968 * t by omega]
  exact (label hp (ray_res18_left t)).trans (label hp (ray_res18_right t)).symm

/-- Primitive ray: k = 88789 + 4194304*t (k % 32 = 21), clock a = 26, odd counts 13/11. -/

theorem ray_res21_left (t : Nat) :
    collatzStep^[26] (12785626 + 603979776 * t) = 303752 + 14348907 * t :=
    iterStep (by unfold collatzStep; split <;> omega : collatzStep (12785626 + 603979776 * t) = 6392813 + 301989888 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (6392813 + 301989888 * t) = 9589220 + 452984832 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (9589220 + 452984832 * t) = 4794610 + 226492416 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4794610 + 226492416 * t) = 2397305 + 113246208 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2397305 + 113246208 * t) = 3595958 + 169869312 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3595958 + 169869312 * t) = 1797979 + 84934656 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1797979 + 84934656 * t) = 2696969 + 127401984 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2696969 + 127401984 * t) = 4045454 + 191102976 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4045454 + 191102976 * t) = 2022727 + 95551488 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2022727 + 95551488 * t) = 3034091 + 143327232 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3034091 + 143327232 * t) = 4551137 + 214990848 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4551137 + 214990848 * t) = 6826706 + 322486272 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (6826706 + 322486272 * t) = 3413353 + 161243136 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3413353 + 161243136 * t) = 5120030 + 241864704 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (5120030 + 241864704 * t) = 2560015 + 120932352 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2560015 + 120932352 * t) = 3840023 + 181398528 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3840023 + 181398528 * t) = 5760035 + 272097792 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (5760035 + 272097792 * t) = 8640053 + 408146688 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (8640053 + 408146688 * t) = 12960080 + 612220032 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (12960080 + 612220032 * t) = 6480040 + 306110016 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (6480040 + 306110016 * t) = 3240020 + 153055008 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3240020 + 153055008 * t) = 1620010 + 76527504 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1620010 + 76527504 * t) = 810005 + 38263752 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (810005 + 38263752 * t) = 1215008 + 57395628 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1215008 + 57395628 * t) = 607504 + 28697814 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (607504 + 28697814 * t) = 303752 + 14348907 * t) (rfl))))))))))))))))))))))))))

theorem ray_res21_right (t : Nat) :
    collatzStep^[26] (115070633 + 5435817984 * t) = 303752 + 14348907 * t :=
    iterStep (by unfold collatzStep; split <;> omega : collatzStep (115070633 + 5435817984 * t) = 172605950 + 8153726976 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (172605950 + 8153726976 * t) = 86302975 + 4076863488 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (86302975 + 4076863488 * t) = 129454463 + 6115295232 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (129454463 + 6115295232 * t) = 194181695 + 9172942848 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (194181695 + 9172942848 * t) = 291272543 + 13759414272 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (291272543 + 13759414272 * t) = 436908815 + 20639121408 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (436908815 + 20639121408 * t) = 655363223 + 30958682112 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (655363223 + 30958682112 * t) = 983044835 + 46438023168 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (983044835 + 46438023168 * t) = 1474567253 + 69657034752 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1474567253 + 69657034752 * t) = 2211850880 + 104485552128 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2211850880 + 104485552128 * t) = 1105925440 + 52242776064 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1105925440 + 52242776064 * t) = 552962720 + 26121388032 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (552962720 + 26121388032 * t) = 276481360 + 13060694016 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (276481360 + 13060694016 * t) = 138240680 + 6530347008 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (138240680 + 6530347008 * t) = 69120340 + 3265173504 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (69120340 + 3265173504 * t) = 34560170 + 1632586752 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (34560170 + 1632586752 * t) = 17280085 + 816293376 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (17280085 + 816293376 * t) = 25920128 + 1224440064 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (25920128 + 1224440064 * t) = 12960064 + 612220032 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (12960064 + 612220032 * t) = 6480032 + 306110016 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (6480032 + 306110016 * t) = 3240016 + 153055008 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3240016 + 153055008 * t) = 1620008 + 76527504 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1620008 + 76527504 * t) = 810004 + 38263752 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (810004 + 38263752 * t) = 405002 + 19131876 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (405002 + 19131876 * t) = 202501 + 9565938 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (202501 + 9565938 * t) = 303752 + 14348907 * t) (rfl))))))))))))))))))))))))))

theorem profile_ray_res21 {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : Nat) :
    Profile P (88789 + 4194304 * t) := by
  unfold Profile
  rw [show 10 + 144 * (88789 + 4194304 * t) = 12785626 + 603979776 * t by omega,
      show 89 + 1296 * (88789 + 4194304 * t) = 115070633 + 5435817984 * t by omega]
  exact (label hp (ray_res21_left t)).trans (label hp (ray_res21_right t)).symm

/-- Primitive ray: k = 86237 + 131072*t (k % 32 = 29), clock a = 21, odd counts 9/7. -/

theorem ray_res29_left (t : Nat) :
    collatzStep^[21] (12418138 + 18874368 * t) = 116552 + 177147 * t :=
    iterStep (by unfold collatzStep; split <;> omega : collatzStep (12418138 + 18874368 * t) = 6209069 + 9437184 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (6209069 + 9437184 * t) = 9313604 + 14155776 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (9313604 + 14155776 * t) = 4656802 + 7077888 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4656802 + 7077888 * t) = 2328401 + 3538944 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2328401 + 3538944 * t) = 3492602 + 5308416 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3492602 + 5308416 * t) = 1746301 + 2654208 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1746301 + 2654208 * t) = 2619452 + 3981312 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2619452 + 3981312 * t) = 1309726 + 1990656 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1309726 + 1990656 * t) = 654863 + 995328 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (654863 + 995328 * t) = 982295 + 1492992 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (982295 + 1492992 * t) = 1473443 + 2239488 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1473443 + 2239488 * t) = 2210165 + 3359232 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2210165 + 3359232 * t) = 3315248 + 5038848 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3315248 + 5038848 * t) = 1657624 + 2519424 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1657624 + 2519424 * t) = 828812 + 1259712 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (828812 + 1259712 * t) = 414406 + 629856 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (414406 + 629856 * t) = 207203 + 314928 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (207203 + 314928 * t) = 310805 + 472392 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (310805 + 472392 * t) = 466208 + 708588 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (466208 + 708588 * t) = 233104 + 354294 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (233104 + 354294 * t) = 116552 + 177147 * t) (rfl)))))))))))))))))))))

theorem ray_res29_right (t : Nat) :
    collatzStep^[21] (111763241 + 169869312 * t) = 116552 + 177147 * t :=
    iterStep (by unfold collatzStep; split <;> omega : collatzStep (111763241 + 169869312 * t) = 167644862 + 254803968 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (167644862 + 254803968 * t) = 83822431 + 127401984 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (83822431 + 127401984 * t) = 125733647 + 191102976 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (125733647 + 191102976 * t) = 188600471 + 286654464 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (188600471 + 286654464 * t) = 282900707 + 429981696 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (282900707 + 429981696 * t) = 424351061 + 644972544 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (424351061 + 644972544 * t) = 636526592 + 967458816 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (636526592 + 967458816 * t) = 318263296 + 483729408 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (318263296 + 483729408 * t) = 159131648 + 241864704 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (159131648 + 241864704 * t) = 79565824 + 120932352 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (79565824 + 120932352 * t) = 39782912 + 60466176 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (39782912 + 60466176 * t) = 19891456 + 30233088 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (19891456 + 30233088 * t) = 9945728 + 15116544 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (9945728 + 15116544 * t) = 4972864 + 7558272 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4972864 + 7558272 * t) = 2486432 + 3779136 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2486432 + 3779136 * t) = 1243216 + 1889568 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1243216 + 1889568 * t) = 621608 + 944784 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (621608 + 944784 * t) = 310804 + 472392 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (310804 + 472392 * t) = 155402 + 236196 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (155402 + 236196 * t) = 77701 + 118098 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (77701 + 118098 * t) = 116552 + 177147 * t) (rfl)))))))))))))))))))))

theorem profile_ray_res29 {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : Nat) :
    Profile P (86237 + 131072 * t) := by
  unfold Profile
  rw [show 10 + 144 * (86237 + 131072 * t) = 12418138 + 18874368 * t by omega,
      show 89 + 1296 * (86237 + 131072 * t) = 111763241 + 169869312 * t by omega]
  exact (label hp (ray_res29_left t)).trans (label hp (ray_res29_right t)).symm

/-- Primitive ray: k = 55109 + 1048576*t (k % 32 = 5), clock a = 24, odd counts 11/9. -/

theorem ray_survivor18369_left (t : Nat) :
    collatzStep^[24] (7935706 + 150994944 * t) = 83792 + 1594323 * t :=
    iterStep (by unfold collatzStep; split <;> omega : collatzStep (7935706 + 150994944 * t) = 3967853 + 75497472 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3967853 + 75497472 * t) = 5951780 + 113246208 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (5951780 + 113246208 * t) = 2975890 + 56623104 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2975890 + 56623104 * t) = 1487945 + 28311552 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1487945 + 28311552 * t) = 2231918 + 42467328 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2231918 + 42467328 * t) = 1115959 + 21233664 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1115959 + 21233664 * t) = 1673939 + 31850496 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1673939 + 31850496 * t) = 2510909 + 47775744 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2510909 + 47775744 * t) = 3766364 + 71663616 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3766364 + 71663616 * t) = 1883182 + 35831808 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1883182 + 35831808 * t) = 941591 + 17915904 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (941591 + 17915904 * t) = 1412387 + 26873856 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1412387 + 26873856 * t) = 2118581 + 40310784 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2118581 + 40310784 * t) = 3177872 + 60466176 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3177872 + 60466176 * t) = 1588936 + 30233088 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1588936 + 30233088 * t) = 794468 + 15116544 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (794468 + 15116544 * t) = 397234 + 7558272 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (397234 + 7558272 * t) = 198617 + 3779136 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (198617 + 3779136 * t) = 297926 + 5668704 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (297926 + 5668704 * t) = 148963 + 2834352 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (148963 + 2834352 * t) = 223445 + 4251528 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (223445 + 4251528 * t) = 335168 + 6377292 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (335168 + 6377292 * t) = 167584 + 3188646 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (167584 + 3188646 * t) = 83792 + 1594323 * t) (rfl))))))))))))))))))))))))

theorem ray_survivor18369_right (t : Nat) :
    collatzStep^[24] (71421353 + 1358954496 * t) = 83792 + 1594323 * t :=
    iterStep (by unfold collatzStep; split <;> omega : collatzStep (71421353 + 1358954496 * t) = 107132030 + 2038431744 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (107132030 + 2038431744 * t) = 53566015 + 1019215872 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (53566015 + 1019215872 * t) = 80349023 + 1528823808 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (80349023 + 1528823808 * t) = 120523535 + 2293235712 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (120523535 + 2293235712 * t) = 180785303 + 3439853568 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (180785303 + 3439853568 * t) = 271177955 + 5159780352 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (271177955 + 5159780352 * t) = 406766933 + 7739670528 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (406766933 + 7739670528 * t) = 610150400 + 11609505792 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (610150400 + 11609505792 * t) = 305075200 + 5804752896 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (305075200 + 5804752896 * t) = 152537600 + 2902376448 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (152537600 + 2902376448 * t) = 76268800 + 1451188224 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (76268800 + 1451188224 * t) = 38134400 + 725594112 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (38134400 + 725594112 * t) = 19067200 + 362797056 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (19067200 + 362797056 * t) = 9533600 + 181398528 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (9533600 + 181398528 * t) = 4766800 + 90699264 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4766800 + 90699264 * t) = 2383400 + 45349632 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2383400 + 45349632 * t) = 1191700 + 22674816 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1191700 + 22674816 * t) = 595850 + 11337408 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (595850 + 11337408 * t) = 297925 + 5668704 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (297925 + 5668704 * t) = 446888 + 8503056 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (446888 + 8503056 * t) = 223444 + 4251528 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (223444 + 4251528 * t) = 111722 + 2125764 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (111722 + 2125764 * t) = 55861 + 1062882 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (55861 + 1062882 * t) = 83792 + 1594323 * t) (rfl))))))))))))))))))))))))

theorem profile_ray_survivor18369 {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : Nat) :
    Profile P (55109 + 1048576 * t) := by
  unfold Profile
  rw [show 10 + 144 * (55109 + 1048576 * t) = 7935706 + 150994944 * t by omega,
      show 89 + 1296 * (55109 + 1048576 * t) = 71421353 + 1358954496 * t by omega]
  exact (label hp (ray_survivor18369_left t)).trans (label hp (ray_survivor18369_right t)).symm

/-- Primitive ray: k = 1263332 + 33554432*t (k % 32 = 4), clock a = 29, odd counts 16/14. -/

theorem ray_survivor421110_left (t : Nat) :
    collatzStep^[29] (181919818 + 4831838208 * t) = 14586473 + 387420489 * t :=
    iterStep (by unfold collatzStep; split <;> omega : collatzStep (181919818 + 4831838208 * t) = 90959909 + 2415919104 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (90959909 + 2415919104 * t) = 136439864 + 3623878656 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (136439864 + 3623878656 * t) = 68219932 + 1811939328 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (68219932 + 1811939328 * t) = 34109966 + 905969664 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (34109966 + 905969664 * t) = 17054983 + 452984832 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (17054983 + 452984832 * t) = 25582475 + 679477248 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (25582475 + 679477248 * t) = 38373713 + 1019215872 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (38373713 + 1019215872 * t) = 57560570 + 1528823808 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (57560570 + 1528823808 * t) = 28780285 + 764411904 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (28780285 + 764411904 * t) = 43170428 + 1146617856 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (43170428 + 1146617856 * t) = 21585214 + 573308928 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (21585214 + 573308928 * t) = 10792607 + 286654464 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (10792607 + 286654464 * t) = 16188911 + 429981696 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (16188911 + 429981696 * t) = 24283367 + 644972544 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (24283367 + 644972544 * t) = 36425051 + 967458816 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (36425051 + 967458816 * t) = 54637577 + 1451188224 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (54637577 + 1451188224 * t) = 81956366 + 2176782336 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (81956366 + 2176782336 * t) = 40978183 + 1088391168 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (40978183 + 1088391168 * t) = 61467275 + 1632586752 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (61467275 + 1632586752 * t) = 92200913 + 2448880128 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (92200913 + 2448880128 * t) = 138301370 + 3673320192 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (138301370 + 3673320192 * t) = 69150685 + 1836660096 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (69150685 + 1836660096 * t) = 103726028 + 2754990144 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (103726028 + 2754990144 * t) = 51863014 + 1377495072 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (51863014 + 1377495072 * t) = 25931507 + 688747536 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (25931507 + 688747536 * t) = 38897261 + 1033121304 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (38897261 + 1033121304 * t) = 58345892 + 1549681956 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (58345892 + 1549681956 * t) = 29172946 + 774840978 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (29172946 + 774840978 * t) = 14586473 + 387420489 * t) (rfl)))))))))))))))))))))))))))))

theorem ray_survivor421110_right (t : Nat) :
    collatzStep^[29] (1637278361 + 43486543872 * t) = 14586473 + 387420489 * t :=
    iterStep (by unfold collatzStep; split <;> omega : collatzStep (1637278361 + 43486543872 * t) = 2455917542 + 65229815808 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2455917542 + 65229815808 * t) = 1227958771 + 32614907904 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1227958771 + 32614907904 * t) = 1841938157 + 48922361856 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1841938157 + 48922361856 * t) = 2762907236 + 73383542784 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2762907236 + 73383542784 * t) = 1381453618 + 36691771392 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1381453618 + 36691771392 * t) = 690726809 + 18345885696 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (690726809 + 18345885696 * t) = 1036090214 + 27518828544 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1036090214 + 27518828544 * t) = 518045107 + 13759414272 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (518045107 + 13759414272 * t) = 777067661 + 20639121408 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (777067661 + 20639121408 * t) = 1165601492 + 30958682112 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1165601492 + 30958682112 * t) = 582800746 + 15479341056 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (582800746 + 15479341056 * t) = 291400373 + 7739670528 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (291400373 + 7739670528 * t) = 437100560 + 11609505792 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (437100560 + 11609505792 * t) = 218550280 + 5804752896 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (218550280 + 5804752896 * t) = 109275140 + 2902376448 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (109275140 + 2902376448 * t) = 54637570 + 1451188224 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (54637570 + 1451188224 * t) = 27318785 + 725594112 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (27318785 + 725594112 * t) = 40978178 + 1088391168 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (40978178 + 1088391168 * t) = 20489089 + 544195584 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (20489089 + 544195584 * t) = 30733634 + 816293376 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (30733634 + 816293376 * t) = 15366817 + 408146688 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (15366817 + 408146688 * t) = 23050226 + 612220032 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (23050226 + 612220032 * t) = 11525113 + 306110016 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (11525113 + 306110016 * t) = 17287670 + 459165024 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (17287670 + 459165024 * t) = 8643835 + 229582512 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (8643835 + 229582512 * t) = 12965753 + 344373768 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (12965753 + 344373768 * t) = 19448630 + 516560652 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (19448630 + 516560652 * t) = 9724315 + 258280326 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (9724315 + 258280326 * t) = 14586473 + 387420489 * t) (rfl)))))))))))))))))))))))))))))

theorem profile_ray_survivor421110 {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : Nat) :
    Profile P (1263332 + 33554432 * t) := by
  unfold Profile
  rw [show 10 + 144 * (1263332 + 33554432 * t) = 181919818 + 4831838208 * t by omega,
      show 89 + 1296 * (1263332 + 33554432 * t) = 1637278361 + 43486543872 * t by omega]
  exact (label hp (ray_survivor421110_left t)).trans (label hp (ray_survivor421110_right t)).symm

/-- Survivor j = 18369: k = 2 + 3j = 55109 is the t = 0 point of its ray,
    and CoveredAdj holds, so the merged adjacent transport gives
    Profile (22 + 32 * 18369) from profile_survivor18369. -/
theorem profile_survivor18369 {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) : Profile P 55109 := by
  have h := profile_ray_survivor18369 hp 0
  simpa using h

theorem coveredAdj_18369 : CoveredAdj 18369 := by
  unfold CoveredAdj; omega

/-- Survivor j = 421110: k = 2 + 3j = 1263332, t = 0 point of its ray. -/
theorem profile_survivor421110 {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) : Profile P 1263332 := by
  have h := profile_ray_survivor421110 hp 0
  simpa using h

theorem coveredAdj_421110 : CoveredAdj 421110 := by
  unfold CoveredAdj; omega

#print axioms ray_clock_eq
#print axioms profile_ray_res18
#print axioms profile_survivor18369
#print axioms profile_survivor421110
