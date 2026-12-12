/- Profile ray ceiling: exactly 29/222 survivors can ever be
   ray-licensed; the other 193 cannot, at any modulus or clock.
   Core-only, no imports. Definitions copied in substance from
   research/profile-ray-license/Rays.lean (#94, merged b79a09c):
   Profile P k := P (10+144k) <-> P (89+1296k), adjacent family
   B = 3178+4608j, Q(b0) = Profile (2+3j), CoveredAdj 222/222,
   merged profile_of_covered_and_small gives Q(B) from
   CoveredAdj j + Profile (2+3j) (not reproved here).

   Shipped here:
   1. `triple_step_universal`: the x3 composition step
      P (10+144k) <-> P (32+432k) holds for ALL k at clock 3
      (both sides reach 4+54k). So one x3 step is free; the
      bottleneck is entirely the second step (32+432k) <-> C,
      and check.py kills every fixed intermediate form
      u+432k (u < 432) and every shift chain U < 1296 at
      modulus m <= 28: at most 2/222 survivors, same as the
      direct ray. Composition does not amplify coverage.
   2. `ray_necessary`: a parity-uniform ray covering k at
      clock a forces the concrete equal-clock meet
      T^a (10+144k) = T^a (89+1296k) with odd-count difference
      exactly 2 (word counts = concrete counts is the parity-
      uniformity hypothesis, discharged computationally in
      check.py for the census).
   3. `no_meet_after_cycle`: once both orbits are in the
      {1,2} cycle, value and odd-count difference are
      2-periodic; if neither residue class mod 2 after cycle
      entry has (meet and difference 2), no later clock does.
      check.py certifies this for 193/222 survivors (cycle
      entry a <= 275, finite check before entry), so by (2)
      no ray at any modulus/clock ever licenses them.
      The other 29 do meet with difference 2 (a <= 122);
      9 of them are now Lean ray-licensed (2 from #94 plus
      7 new below, m <= 45, clock <= 49).
   No Collatz, Residual11, StepOn, or discharge claim for any
   parent, including the 35 obstructed at cap 48. Added
   reach != discharge; a uniform license must now be
   non-ray: a license theorem or a j-uniform clock argument
   that does not factor through an affine Profile ray. -/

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

/-- Odd-step count of the first `a` iterates starting at `n`. -/
def oddCount : Nat → Nat → Nat
  | _, 0 => 0
  | n, a + 1 => (if n % 2 = 0 then 0 else 1) + oddCount (collatzStep n) a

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

/-- Universal x3 step, left side: clock 3 to `4 + 54k` for all k.
    Parity pattern even/odd/even is uniform because every
    coefficient is even. -/
theorem triple_left (k : Nat) :
    collatzStep^[3] (10 + 144 * k) = 4 + 54 * k :=
  iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (10 + 144 * k) = 5 + 72 * k)
    (iterStep (by unfold collatzStep; split <;> omega :
        collatzStep (5 + 72 * k) = 8 + 108 * k)
      (iterStep (by unfold collatzStep; split <;> omega :
          collatzStep (8 + 108 * k) = 4 + 54 * k) (rfl)))

/-- Universal x3 step, right side: `32 + 432k = 3*(10+144k)+2`
    also reaches `4 + 54k` at clock 3, for all k. -/
theorem triple_right (k : Nat) :
    collatzStep^[3] (32 + 432 * k) = 4 + 54 * k :=
  iterStep (by unfold collatzStep; split <;> omega :
      collatzStep (32 + 432 * k) = 16 + 216 * k)
    (iterStep (by unfold collatzStep; split <;> omega :
        collatzStep (16 + 216 * k) = 8 + 108 * k)
      (iterStep (by unfold collatzStep; split <;> omega :
          collatzStep (8 + 108 * k) = 4 + 54 * k) (rfl)))

/-- The first x3 composition step is free for every k. The
    second step `(32+432k) <-> (89+1296k)` is the whole
    bottleneck; check.py shows no fixed intermediate form
    beats the direct ray on survivors. -/
theorem triple_step_universal {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (k : Nat) :
    P (10 + 144 * k) ↔ P (32 + 432 * k) :=
  (label hp (triple_left k)).trans (label hp (triple_right k)).symm

/-- Ray necessity (interface form). If a parity-uniform ray on
    `k = r + 2^m t` joins at clock `a` to a common affine form,
    and the affine word odd counts `oL, oR` satisfy the
    coefficient equations of #94 (so `oL = oR + 2` is the
    equal-clock conclusion, taken here as hypothesis `hword`)
    and equal the concrete odd counts at the covered `k`
    (parity uniformity, hypothesis `hcountL/hcountR`), then
    the concrete orbits meet at equal clock `a` with
    odd-count difference exactly 2. -/
theorem ray_necessary {r m a oL oR u v t : Nat}
    (hL : collatzStep^[a] (10 + 144 * (r + 2 ^ m * t)) = u + v * t)
    (hR : collatzStep^[a] (89 + 1296 * (r + 2 ^ m * t)) = u + v * t)
    (hword : oL = oR + 2)
    (hcountL : oddCount (10 + 144 * (r + 2 ^ m * t)) a = oL)
    (hcountR : oddCount (89 + 1296 * (r + 2 ^ m * t)) a = oR) :
    collatzStep^[a] (10 + 144 * (r + 2 ^ m * t))
      = collatzStep^[a] (89 + 1296 * (r + 2 ^ m * t))
    ∧ oddCount (10 + 144 * (r + 2 ^ m * t)) a
      = oddCount (89 + 1296 * (r + 2 ^ m * t)) a + 2 := by
  constructor
  · rw [hL, hR]
  · rw [hcountL, hcountR, hword]

theorem iterate_add_apply (f : Nat → Nat) (a b x : Nat) :
    f^[a + b] x = f^[b] (f^[a] x) := by
  induction a generalizing x with
  | zero => simp [Function.iterate]
  | succ n ih =>
    rw [show n + 1 + b = (n + b) + 1 by omega,
      Function.iterate_succ_apply, ih, Function.iterate_succ_apply]

theorem oddCount_add (x a b : Nat) :
    oddCount x (a + b) = oddCount x a + oddCount (collatzStep^[a] x) b := by
  induction a generalizing x with
  | zero => simp [oddCount, Function.iterate]
  | succ n ih =>
    have e1 : oddCount x (n + 1 + b)
        = (if x % 2 = 0 then 0 else 1) + oddCount (collatzStep x) (n + b) := by
      rw [show n + 1 + b = (n + b) + 1 by omega]; rfl
    have e2 : oddCount x (n + 1)
        = (if x % 2 = 0 then 0 else 1) + oddCount (collatzStep x) n := rfl
    have hstep : collatzStep^[n + 1] x = collatzStep^[n] (collatzStep x) := rfl
    rw [e1, e2, ih, hstep]
    omega

/-- Cycle facts: `T 1 = 2`, `T 2 = 1`, so from `{1,2}` the
    orbit is 2-periodic and each 2 steps add exactly one
    odd count. -/
theorem cycle_two_step {x : Nat} (hx : x = 1 ∨ x = 2) :
    collatzStep^[2] x = x ∧ oddCount x 2 = 1 := by
  rcases hx with rfl | rfl <;> decide

theorem cycle_periodic {x : Nat} (hx : x = 1 ∨ x = 2) (t : Nat) :
    collatzStep^[2 * t] x = x ∧ oddCount x (2 * t) = t := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    have h2 := cycle_two_step hx
    constructor
    · rw [show 2 * (t + 1) = 2 * t + 2 by omega,
        iterate_add_apply, ih.1, h2.1]
    · rw [show 2 * (t + 1) = 2 * t + 2 by omega,
        oddCount_add, ih.1, ih.2, h2.2]

/-- No equal-clock meet with odd-count difference 2 at or
    after cycle entry, provided neither residue class mod 2
    at entry already has one. This is the forever obstruction:
    combined with `ray_necessary`, a survivor satisfying the
    entry hypotheses (certified in check.py for 193/222, with
    the finite pre-entry clocks checked there) admits no
    parity-uniform Profile ray at any modulus or clock. -/
theorem no_meet_after_cycle {x y A : Nat}
    (hx : collatzStep^[A] x = 1 ∨ collatzStep^[A] x = 2)
    (hy : collatzStep^[A] y = 1 ∨ collatzStep^[A] y = 2)
    (h0 : oddCount x A ≠ oddCount y A + 2
      ∨ collatzStep^[A] x ≠ collatzStep^[A] y)
    (h1 : oddCount x (A + 1) ≠ oddCount y (A + 1) + 2
      ∨ collatzStep^[A + 1] x ≠ collatzStep^[A + 1] y)
    {a : Nat} (ha : A ≤ a) :
    ¬ (collatzStep^[a] x = collatzStep^[a] y
      ∧ oddCount x a = oddCount y a + 2) := by
  intro hmeet
  obtain ⟨t, ht⟩ : ∃ t, a = A + t := ⟨a - A, by omega⟩
  obtain ⟨s, hs | hs⟩ : ∃ s, t = s + s ∨ t = 2 * s + 1 := ⟨t / 2, by omega⟩
  · -- a = A + 2s
    have hax : collatzStep^[a] x = collatzStep^[A] x := by
      rw [ht, hs, show A + (s + s) = A + 2 * s by omega,
        iterate_add_apply, (cycle_periodic hx s).1]
    have hay : collatzStep^[a] y = collatzStep^[A] y := by
      rw [ht, hs, show A + (s + s) = A + 2 * s by omega,
        iterate_add_apply, (cycle_periodic hy s).1]
    have hcx : oddCount x a = oddCount x A + s := by
      rw [ht, hs, show A + (s + s) = A + 2 * s by omega,
        oddCount_add, (cycle_periodic hx s).2]
    have hcy : oddCount y a = oddCount y A + s := by
      rw [ht, hs, show A + (s + s) = A + 2 * s by omega,
        oddCount_add, (cycle_periodic hy s).2]
    rcases h0 with hne | hne
    · exact hne (by omega)
    · exact hne (by rw [← hax, ← hay]; exact hmeet.1)
  · -- a = A + 1 + 2s
    have hx1 : collatzStep^[A + 1] x = 1 ∨ collatzStep^[A + 1] x = 2 := by
      rw [iterate_add_apply]
      rcases hx with h | h <;> rw [h] <;> decide
    have hy1 : collatzStep^[A + 1] y = 1 ∨ collatzStep^[A + 1] y = 2 := by
      rw [iterate_add_apply]
      rcases hy with h | h <;> rw [h] <;> decide
    have hax : collatzStep^[a] x = collatzStep^[A + 1] x := by
      rw [ht, hs, show A + (2 * s + 1) = (A + 1) + 2 * s by omega,
        iterate_add_apply, (cycle_periodic hx1 s).1]
    have hay : collatzStep^[a] y = collatzStep^[A + 1] y := by
      rw [ht, hs, show A + (2 * s + 1) = (A + 1) + 2 * s by omega,
        iterate_add_apply, (cycle_periodic hy1 s).1]
    have hcx : oddCount x a = oddCount x (A + 1) + s := by
      rw [ht, hs, show A + (2 * s + 1) = (A + 1) + 2 * s by omega,
        oddCount_add, (cycle_periodic hx1 s).2]
    have hcy : oddCount y a = oddCount y (A + 1) + s := by
      rw [ht, hs, show A + (2 * s + 1) = (A + 1) + 2 * s by omega,
        oddCount_add, (cycle_periodic hy1 s).2]
    rcases h1 with hne | hne
    · exact hne (by omega)
    · exact hne (by rw [← hax, ← hay]; exact hmeet.1)

/-- Survivor ray: j=38656, k=115970+2^33t, clock a=37, odd 16/14. -/

theorem ray_survivor38656_left (t : Nat) :
    collatzStep^[37] (16699690 + 1236950581248 * t) = 5231 + 387420489 * t :=
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (16699690 + 1236950581248 * t) = 8349845 + 618475290624 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (8349845 + 618475290624 * t) = 12524768 + 927712935936 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (12524768 + 927712935936 * t) = 6262384 + 463856467968 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (6262384 + 463856467968 * t) = 3131192 + 231928233984 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3131192 + 231928233984 * t) = 1565596 + 115964116992 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1565596 + 115964116992 * t) = 782798 + 57982058496 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (782798 + 57982058496 * t) = 391399 + 28991029248 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (391399 + 28991029248 * t) = 587099 + 43486543872 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (587099 + 43486543872 * t) = 880649 + 65229815808 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (880649 + 65229815808 * t) = 1320974 + 97844723712 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1320974 + 97844723712 * t) = 660487 + 48922361856 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (660487 + 48922361856 * t) = 990731 + 73383542784 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (990731 + 73383542784 * t) = 1486097 + 110075314176 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1486097 + 110075314176 * t) = 2229146 + 165112971264 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2229146 + 165112971264 * t) = 1114573 + 82556485632 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1114573 + 82556485632 * t) = 1671860 + 123834728448 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1671860 + 123834728448 * t) = 835930 + 61917364224 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (835930 + 61917364224 * t) = 417965 + 30958682112 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (417965 + 30958682112 * t) = 626948 + 46438023168 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (626948 + 46438023168 * t) = 313474 + 23219011584 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (313474 + 23219011584 * t) = 156737 + 11609505792 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (156737 + 11609505792 * t) = 235106 + 17414258688 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (235106 + 17414258688 * t) = 117553 + 8707129344 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (117553 + 8707129344 * t) = 176330 + 13060694016 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (176330 + 13060694016 * t) = 88165 + 6530347008 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (88165 + 6530347008 * t) = 132248 + 9795520512 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (132248 + 9795520512 * t) = 66124 + 4897760256 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (66124 + 4897760256 * t) = 33062 + 2448880128 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (33062 + 2448880128 * t) = 16531 + 1224440064 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (16531 + 1224440064 * t) = 24797 + 1836660096 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (24797 + 1836660096 * t) = 37196 + 2754990144 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (37196 + 2754990144 * t) = 18598 + 1377495072 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (18598 + 1377495072 * t) = 9299 + 688747536 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (9299 + 688747536 * t) = 13949 + 1033121304 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (13949 + 1033121304 * t) = 20924 + 1549681956 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (20924 + 1549681956 * t) = 10462 + 774840978 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (10462 + 774840978 * t) = 5231 + 387420489 * t) (rfl))))))))))))))))))))))))))))))))))))))

theorem ray_survivor38656_right (t : Nat) :
    collatzStep^[37] (150297209 + 11132555231232 * t) = 5231 + 387420489 * t :=
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (150297209 + 11132555231232 * t) = 225445814 + 16698832846848 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (225445814 + 16698832846848 * t) = 112722907 + 8349416423424 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (112722907 + 8349416423424 * t) = 169084361 + 12524124635136 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (169084361 + 12524124635136 * t) = 253626542 + 18786186952704 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (253626542 + 18786186952704 * t) = 126813271 + 9393093476352 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (126813271 + 9393093476352 * t) = 190219907 + 14089640214528 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (190219907 + 14089640214528 * t) = 285329861 + 21134460321792 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (285329861 + 21134460321792 * t) = 427994792 + 31701690482688 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (427994792 + 31701690482688 * t) = 213997396 + 15850845241344 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (213997396 + 15850845241344 * t) = 106998698 + 7925422620672 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (106998698 + 7925422620672 * t) = 53499349 + 3962711310336 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (53499349 + 3962711310336 * t) = 80249024 + 5944066965504 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (80249024 + 5944066965504 * t) = 40124512 + 2972033482752 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (40124512 + 2972033482752 * t) = 20062256 + 1486016741376 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (20062256 + 1486016741376 * t) = 10031128 + 743008370688 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (10031128 + 743008370688 * t) = 5015564 + 371504185344 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (5015564 + 371504185344 * t) = 2507782 + 185752092672 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2507782 + 185752092672 * t) = 1253891 + 92876046336 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1253891 + 92876046336 * t) = 1880837 + 139314069504 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1880837 + 139314069504 * t) = 2821256 + 208971104256 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2821256 + 208971104256 * t) = 1410628 + 104485552128 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1410628 + 104485552128 * t) = 705314 + 52242776064 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (705314 + 52242776064 * t) = 352657 + 26121388032 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (352657 + 26121388032 * t) = 528986 + 39182082048 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (528986 + 39182082048 * t) = 264493 + 19591041024 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (264493 + 19591041024 * t) = 396740 + 29386561536 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (396740 + 29386561536 * t) = 198370 + 14693280768 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (198370 + 14693280768 * t) = 99185 + 7346640384 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (99185 + 7346640384 * t) = 148778 + 11019960576 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (148778 + 11019960576 * t) = 74389 + 5509980288 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (74389 + 5509980288 * t) = 111584 + 8264970432 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (111584 + 8264970432 * t) = 55792 + 4132485216 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (55792 + 4132485216 * t) = 27896 + 2066242608 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (27896 + 2066242608 * t) = 13948 + 1033121304 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (13948 + 1033121304 * t) = 6974 + 516560652 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (6974 + 516560652 * t) = 3487 + 258280326 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3487 + 258280326 * t) = 5231 + 387420489 * t) (rfl))))))))))))))))))))))))))))))))))))))

theorem profile_survivor38656 {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : Nat) :
    Profile P (115970 + 8589934592 * t) := by
  unfold Profile
  rw [show 10 + 144 * (115970 + 8589934592 * t) = 16699690 + 1236950581248 * t by omega,
      show 89 + 1296 * (115970 + 8589934592 * t) = 150297209 + 11132555231232 * t by omega]
  exact (label hp (ray_survivor38656_left t)).trans (label hp (ray_survivor38656_right t)).symm

theorem coveredAdj_38656 : CoveredAdj 38656 := by unfold CoveredAdj; omega

/-- Survivor ray: j=11008, k=33026+2^35t, clock a=39, odd 19/17. -/

theorem ray_survivor11008_left (t : Nat) :
    collatzStep^[39] (4755754 + 4947802324992 * t) = 10055 + 10460353203 * t :=
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4755754 + 4947802324992 * t) = 2377877 + 2473901162496 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2377877 + 2473901162496 * t) = 3566816 + 3710851743744 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3566816 + 3710851743744 * t) = 1783408 + 1855425871872 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1783408 + 1855425871872 * t) = 891704 + 927712935936 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (891704 + 927712935936 * t) = 445852 + 463856467968 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (445852 + 463856467968 * t) = 222926 + 231928233984 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (222926 + 231928233984 * t) = 111463 + 115964116992 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (111463 + 115964116992 * t) = 167195 + 173946175488 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (167195 + 173946175488 * t) = 250793 + 260919263232 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (250793 + 260919263232 * t) = 376190 + 391378894848 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (376190 + 391378894848 * t) = 188095 + 195689447424 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (188095 + 195689447424 * t) = 282143 + 293534171136 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (282143 + 293534171136 * t) = 423215 + 440301256704 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (423215 + 440301256704 * t) = 634823 + 660451885056 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (634823 + 660451885056 * t) = 952235 + 990677827584 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (952235 + 990677827584 * t) = 1428353 + 1486016741376 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1428353 + 1486016741376 * t) = 2142530 + 2229025112064 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2142530 + 2229025112064 * t) = 1071265 + 1114512556032 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1071265 + 1114512556032 * t) = 1606898 + 1671768834048 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1606898 + 1671768834048 * t) = 803449 + 835884417024 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (803449 + 835884417024 * t) = 1205174 + 1253826625536 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1205174 + 1253826625536 * t) = 602587 + 626913312768 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (602587 + 626913312768 * t) = 903881 + 940369969152 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (903881 + 940369969152 * t) = 1355822 + 1410554953728 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1355822 + 1410554953728 * t) = 677911 + 705277476864 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (677911 + 705277476864 * t) = 1016867 + 1057916215296 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1016867 + 1057916215296 * t) = 1525301 + 1586874322944 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1525301 + 1586874322944 * t) = 2287952 + 2380311484416 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2287952 + 2380311484416 * t) = 1143976 + 1190155742208 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1143976 + 1190155742208 * t) = 571988 + 595077871104 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (571988 + 595077871104 * t) = 285994 + 297538935552 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (285994 + 297538935552 * t) = 142997 + 148769467776 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (142997 + 148769467776 * t) = 214496 + 223154201664 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (214496 + 223154201664 * t) = 107248 + 111577100832 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (107248 + 111577100832 * t) = 53624 + 55788550416 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (53624 + 55788550416 * t) = 26812 + 27894275208 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (26812 + 27894275208 * t) = 13406 + 13947137604 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (13406 + 13947137604 * t) = 6703 + 6973568802 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (6703 + 6973568802 * t) = 10055 + 10460353203 * t) (rfl))))))))))))))))))))))))))))))))))))))))

theorem ray_survivor11008_right (t : Nat) :
    collatzStep^[39] (42801785 + 44530220924928 * t) = 10055 + 10460353203 * t :=
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (42801785 + 44530220924928 * t) = 64202678 + 66795331387392 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (64202678 + 66795331387392 * t) = 32101339 + 33397665693696 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (32101339 + 33397665693696 * t) = 48152009 + 50096498540544 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (48152009 + 50096498540544 * t) = 72228014 + 75144747810816 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (72228014 + 75144747810816 * t) = 36114007 + 37572373905408 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (36114007 + 37572373905408 * t) = 54171011 + 56358560858112 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (54171011 + 56358560858112 * t) = 81256517 + 84537841287168 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (81256517 + 84537841287168 * t) = 121884776 + 126806761930752 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (121884776 + 126806761930752 * t) = 60942388 + 63403380965376 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (60942388 + 63403380965376 * t) = 30471194 + 31701690482688 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (30471194 + 31701690482688 * t) = 15235597 + 15850845241344 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (15235597 + 15850845241344 * t) = 22853396 + 23776267862016 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (22853396 + 23776267862016 * t) = 11426698 + 11888133931008 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (11426698 + 11888133931008 * t) = 5713349 + 5944066965504 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (5713349 + 5944066965504 * t) = 8570024 + 8916100448256 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (8570024 + 8916100448256 * t) = 4285012 + 4458050224128 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4285012 + 4458050224128 * t) = 2142506 + 2229025112064 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2142506 + 2229025112064 * t) = 1071253 + 1114512556032 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1071253 + 1114512556032 * t) = 1606880 + 1671768834048 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1606880 + 1671768834048 * t) = 803440 + 835884417024 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (803440 + 835884417024 * t) = 401720 + 417942208512 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (401720 + 417942208512 * t) = 200860 + 208971104256 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (200860 + 208971104256 * t) = 100430 + 104485552128 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (100430 + 104485552128 * t) = 50215 + 52242776064 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (50215 + 52242776064 * t) = 75323 + 78364164096 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (75323 + 78364164096 * t) = 112985 + 117546246144 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (112985 + 117546246144 * t) = 169478 + 176319369216 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (169478 + 176319369216 * t) = 84739 + 88159684608 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (84739 + 88159684608 * t) = 127109 + 132239526912 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (127109 + 132239526912 * t) = 190664 + 198359290368 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (190664 + 198359290368 * t) = 95332 + 99179645184 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (95332 + 99179645184 * t) = 47666 + 49589822592 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (47666 + 49589822592 * t) = 23833 + 24794911296 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (23833 + 24794911296 * t) = 35750 + 37192366944 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (35750 + 37192366944 * t) = 17875 + 18596183472 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (17875 + 18596183472 * t) = 26813 + 27894275208 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (26813 + 27894275208 * t) = 40220 + 41841412812 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (40220 + 41841412812 * t) = 20110 + 20920706406 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (20110 + 20920706406 * t) = 10055 + 10460353203 * t) (rfl))))))))))))))))))))))))))))))))))))))))

theorem profile_survivor11008 {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : Nat) :
    Profile P (33026 + 34359738368 * t) := by
  unfold Profile
  rw [show 10 + 144 * (33026 + 34359738368 * t) = 4755754 + 4947802324992 * t by omega,
      show 89 + 1296 * (33026 + 34359738368 * t) = 42801785 + 44530220924928 * t by omega]
  exact (label hp (ray_survivor11008_left t)).trans (label hp (ray_survivor11008_right t)).symm

theorem coveredAdj_11008 : CoveredAdj 11008 := by unfold CoveredAdj; omega

/-- Survivor ray: j=8438, k=25316+2^39t, clock a=43, odd 22/20. -/

theorem ray_survivor8438_left (t : Nat) :
    collatzStep^[43] (3645514 + 79164837199872 * t) = 13007 + 282429536481 * t :=
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3645514 + 79164837199872 * t) = 1822757 + 39582418599936 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1822757 + 39582418599936 * t) = 2734136 + 59373627899904 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2734136 + 59373627899904 * t) = 1367068 + 29686813949952 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1367068 + 29686813949952 * t) = 683534 + 14843406974976 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (683534 + 14843406974976 * t) = 341767 + 7421703487488 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (341767 + 7421703487488 * t) = 512651 + 11132555231232 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (512651 + 11132555231232 * t) = 768977 + 16698832846848 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (768977 + 16698832846848 * t) = 1153466 + 25048249270272 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1153466 + 25048249270272 * t) = 576733 + 12524124635136 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (576733 + 12524124635136 * t) = 865100 + 18786186952704 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (865100 + 18786186952704 * t) = 432550 + 9393093476352 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (432550 + 9393093476352 * t) = 216275 + 4696546738176 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (216275 + 4696546738176 * t) = 324413 + 7044820107264 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (324413 + 7044820107264 * t) = 486620 + 10567230160896 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (486620 + 10567230160896 * t) = 243310 + 5283615080448 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (243310 + 5283615080448 * t) = 121655 + 2641807540224 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (121655 + 2641807540224 * t) = 182483 + 3962711310336 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (182483 + 3962711310336 * t) = 273725 + 5944066965504 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (273725 + 5944066965504 * t) = 410588 + 8916100448256 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (410588 + 8916100448256 * t) = 205294 + 4458050224128 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (205294 + 4458050224128 * t) = 102647 + 2229025112064 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (102647 + 2229025112064 * t) = 153971 + 3343537668096 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (153971 + 3343537668096 * t) = 230957 + 5015306502144 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (230957 + 5015306502144 * t) = 346436 + 7522959753216 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (346436 + 7522959753216 * t) = 173218 + 3761479876608 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (173218 + 3761479876608 * t) = 86609 + 1880739938304 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (86609 + 1880739938304 * t) = 129914 + 2821109907456 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (129914 + 2821109907456 * t) = 64957 + 1410554953728 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (64957 + 1410554953728 * t) = 97436 + 2115832430592 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (97436 + 2115832430592 * t) = 48718 + 1057916215296 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (48718 + 1057916215296 * t) = 24359 + 528958107648 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (24359 + 528958107648 * t) = 36539 + 793437161472 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (36539 + 793437161472 * t) = 54809 + 1190155742208 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (54809 + 1190155742208 * t) = 82214 + 1785233613312 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (82214 + 1785233613312 * t) = 41107 + 892616806656 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (41107 + 892616806656 * t) = 61661 + 1338925209984 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (61661 + 1338925209984 * t) = 92492 + 2008387814976 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (92492 + 2008387814976 * t) = 46246 + 1004193907488 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (46246 + 1004193907488 * t) = 23123 + 502096953744 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (23123 + 502096953744 * t) = 34685 + 753145430616 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (34685 + 753145430616 * t) = 52028 + 1129718145924 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (52028 + 1129718145924 * t) = 26014 + 564859072962 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (26014 + 564859072962 * t) = 13007 + 282429536481 * t) (rfl))))))))))))))))))))))))))))))))))))))))))))

theorem ray_survivor8438_right (t : Nat) :
    collatzStep^[43] (32809625 + 712483534798848 * t) = 13007 + 282429536481 * t :=
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (32809625 + 712483534798848 * t) = 49214438 + 1068725302198272 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (49214438 + 1068725302198272 * t) = 24607219 + 534362651099136 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (24607219 + 534362651099136 * t) = 36910829 + 801543976648704 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (36910829 + 801543976648704 * t) = 55366244 + 1202315964973056 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (55366244 + 1202315964973056 * t) = 27683122 + 601157982486528 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (27683122 + 601157982486528 * t) = 13841561 + 300578991243264 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (13841561 + 300578991243264 * t) = 20762342 + 450868486864896 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (20762342 + 450868486864896 * t) = 10381171 + 225434243432448 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (10381171 + 225434243432448 * t) = 15571757 + 338151365148672 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (15571757 + 338151365148672 * t) = 23357636 + 507227047723008 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (23357636 + 507227047723008 * t) = 11678818 + 253613523861504 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (11678818 + 253613523861504 * t) = 5839409 + 126806761930752 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (5839409 + 126806761930752 * t) = 8759114 + 190210142896128 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (8759114 + 190210142896128 * t) = 4379557 + 95105071448064 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4379557 + 95105071448064 * t) = 6569336 + 142657607172096 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (6569336 + 142657607172096 * t) = 3284668 + 71328803586048 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3284668 + 71328803586048 * t) = 1642334 + 35664401793024 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1642334 + 35664401793024 * t) = 821167 + 17832200896512 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (821167 + 17832200896512 * t) = 1231751 + 26748301344768 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1231751 + 26748301344768 * t) = 1847627 + 40122452017152 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1847627 + 40122452017152 * t) = 2771441 + 60183678025728 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2771441 + 60183678025728 * t) = 4157162 + 90275517038592 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4157162 + 90275517038592 * t) = 2078581 + 45137758519296 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2078581 + 45137758519296 * t) = 3117872 + 67706637778944 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3117872 + 67706637778944 * t) = 1558936 + 33853318889472 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1558936 + 33853318889472 * t) = 779468 + 16926659444736 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (779468 + 16926659444736 * t) = 389734 + 8463329722368 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (389734 + 8463329722368 * t) = 194867 + 4231664861184 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (194867 + 4231664861184 * t) = 292301 + 6347497291776 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (292301 + 6347497291776 * t) = 438452 + 9521245937664 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (438452 + 9521245937664 * t) = 219226 + 4760622968832 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (219226 + 4760622968832 * t) = 109613 + 2380311484416 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (109613 + 2380311484416 * t) = 164420 + 3570467226624 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (164420 + 3570467226624 * t) = 82210 + 1785233613312 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (82210 + 1785233613312 * t) = 41105 + 892616806656 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (41105 + 892616806656 * t) = 61658 + 1338925209984 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (61658 + 1338925209984 * t) = 30829 + 669462604992 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (30829 + 669462604992 * t) = 46244 + 1004193907488 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (46244 + 1004193907488 * t) = 23122 + 502096953744 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (23122 + 502096953744 * t) = 11561 + 251048476872 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (11561 + 251048476872 * t) = 17342 + 376572715308 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (17342 + 376572715308 * t) = 8671 + 188286357654 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (8671 + 188286357654 * t) = 13007 + 282429536481 * t) (rfl))))))))))))))))))))))))))))))))))))))))))))

theorem profile_survivor8438 {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : Nat) :
    Profile P (25316 + 549755813888 * t) := by
  unfold Profile
  rw [show 10 + 144 * (25316 + 549755813888 * t) = 3645514 + 79164837199872 * t by omega,
      show 89 + 1296 * (25316 + 549755813888 * t) = 32809625 + 712483534798848 * t by omega]
  exact (label hp (ray_survivor8438_left t)).trans (label hp (ray_survivor8438_right t)).symm

theorem coveredAdj_8438 : CoveredAdj 8438 := by unfold CoveredAdj; omega

/-- Survivor ray: j=2433, k=7301+2^40t, clock a=44, odd 20/18. -/

theorem ray_survivor2433_left (t : Nat) :
    collatzStep^[44] (1051354 + 158329674399744 * t) = 209 + 31381059609 * t :=
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1051354 + 158329674399744 * t) = 525677 + 79164837199872 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (525677 + 79164837199872 * t) = 788516 + 118747255799808 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (788516 + 118747255799808 * t) = 394258 + 59373627899904 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (394258 + 59373627899904 * t) = 197129 + 29686813949952 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (197129 + 29686813949952 * t) = 295694 + 44530220924928 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (295694 + 44530220924928 * t) = 147847 + 22265110462464 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (147847 + 22265110462464 * t) = 221771 + 33397665693696 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (221771 + 33397665693696 * t) = 332657 + 50096498540544 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (332657 + 50096498540544 * t) = 498986 + 75144747810816 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (498986 + 75144747810816 * t) = 249493 + 37572373905408 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (249493 + 37572373905408 * t) = 374240 + 56358560858112 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (374240 + 56358560858112 * t) = 187120 + 28179280429056 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (187120 + 28179280429056 * t) = 93560 + 14089640214528 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (93560 + 14089640214528 * t) = 46780 + 7044820107264 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (46780 + 7044820107264 * t) = 23390 + 3522410053632 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (23390 + 3522410053632 * t) = 11695 + 1761205026816 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (11695 + 1761205026816 * t) = 17543 + 2641807540224 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (17543 + 2641807540224 * t) = 26315 + 3962711310336 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (26315 + 3962711310336 * t) = 39473 + 5944066965504 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (39473 + 5944066965504 * t) = 59210 + 8916100448256 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (59210 + 8916100448256 * t) = 29605 + 4458050224128 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (29605 + 4458050224128 * t) = 44408 + 6687075336192 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (44408 + 6687075336192 * t) = 22204 + 3343537668096 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (22204 + 3343537668096 * t) = 11102 + 1671768834048 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (11102 + 1671768834048 * t) = 5551 + 835884417024 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (5551 + 835884417024 * t) = 8327 + 1253826625536 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (8327 + 1253826625536 * t) = 12491 + 1880739938304 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (12491 + 1880739938304 * t) = 18737 + 2821109907456 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (18737 + 2821109907456 * t) = 28106 + 4231664861184 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (28106 + 4231664861184 * t) = 14053 + 2115832430592 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (14053 + 2115832430592 * t) = 21080 + 3173748645888 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (21080 + 3173748645888 * t) = 10540 + 1586874322944 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (10540 + 1586874322944 * t) = 5270 + 793437161472 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (5270 + 793437161472 * t) = 2635 + 396718580736 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2635 + 396718580736 * t) = 3953 + 595077871104 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3953 + 595077871104 * t) = 5930 + 892616806656 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (5930 + 892616806656 * t) = 2965 + 446308403328 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2965 + 446308403328 * t) = 4448 + 669462604992 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4448 + 669462604992 * t) = 2224 + 334731302496 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2224 + 334731302496 * t) = 1112 + 167365651248 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1112 + 167365651248 * t) = 556 + 83682825624 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (556 + 83682825624 * t) = 278 + 41841412812 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (278 + 41841412812 * t) = 139 + 20920706406 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (139 + 20920706406 * t) = 209 + 31381059609 * t) (rfl)))))))))))))))))))))))))))))))))))))))))))))

theorem ray_survivor2433_right (t : Nat) :
    collatzStep^[44] (9462185 + 1424967069597696 * t) = 209 + 31381059609 * t :=
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (9462185 + 1424967069597696 * t) = 14193278 + 2137450604396544 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (14193278 + 2137450604396544 * t) = 7096639 + 1068725302198272 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (7096639 + 1068725302198272 * t) = 10644959 + 1603087953297408 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (10644959 + 1603087953297408 * t) = 15967439 + 2404631929946112 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (15967439 + 2404631929946112 * t) = 23951159 + 3606947894919168 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (23951159 + 3606947894919168 * t) = 35926739 + 5410421842378752 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (35926739 + 5410421842378752 * t) = 53890109 + 8115632763568128 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (53890109 + 8115632763568128 * t) = 80835164 + 12173449145352192 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (80835164 + 12173449145352192 * t) = 40417582 + 6086724572676096 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (40417582 + 6086724572676096 * t) = 20208791 + 3043362286338048 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (20208791 + 3043362286338048 * t) = 30313187 + 4565043429507072 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (30313187 + 4565043429507072 * t) = 45469781 + 6847565144260608 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (45469781 + 6847565144260608 * t) = 68204672 + 10271347716390912 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (68204672 + 10271347716390912 * t) = 34102336 + 5135673858195456 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (34102336 + 5135673858195456 * t) = 17051168 + 2567836929097728 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (17051168 + 2567836929097728 * t) = 8525584 + 1283918464548864 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (8525584 + 1283918464548864 * t) = 4262792 + 641959232274432 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4262792 + 641959232274432 * t) = 2131396 + 320979616137216 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2131396 + 320979616137216 * t) = 1065698 + 160489808068608 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1065698 + 160489808068608 * t) = 532849 + 80244904034304 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (532849 + 80244904034304 * t) = 799274 + 120367356051456 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (799274 + 120367356051456 * t) = 399637 + 60183678025728 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (399637 + 60183678025728 * t) = 599456 + 90275517038592 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (599456 + 90275517038592 * t) = 299728 + 45137758519296 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (299728 + 45137758519296 * t) = 149864 + 22568879259648 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (149864 + 22568879259648 * t) = 74932 + 11284439629824 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (74932 + 11284439629824 * t) = 37466 + 5642219814912 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (37466 + 5642219814912 * t) = 18733 + 2821109907456 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (18733 + 2821109907456 * t) = 28100 + 4231664861184 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (28100 + 4231664861184 * t) = 14050 + 2115832430592 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (14050 + 2115832430592 * t) = 7025 + 1057916215296 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (7025 + 1057916215296 * t) = 10538 + 1586874322944 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (10538 + 1586874322944 * t) = 5269 + 793437161472 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (5269 + 793437161472 * t) = 7904 + 1190155742208 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (7904 + 1190155742208 * t) = 3952 + 595077871104 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3952 + 595077871104 * t) = 1976 + 297538935552 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1976 + 297538935552 * t) = 988 + 148769467776 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (988 + 148769467776 * t) = 494 + 74384733888 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (494 + 74384733888 * t) = 247 + 37192366944 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (247 + 37192366944 * t) = 371 + 55788550416 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (371 + 55788550416 * t) = 557 + 83682825624 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (557 + 83682825624 * t) = 836 + 125524238436 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (836 + 125524238436 * t) = 418 + 62762119218 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (418 + 62762119218 * t) = 209 + 31381059609 * t) (rfl)))))))))))))))))))))))))))))))))))))))))))))

theorem profile_survivor2433 {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : Nat) :
    Profile P (7301 + 1099511627776 * t) := by
  unfold Profile
  rw [show 10 + 144 * (7301 + 1099511627776 * t) = 1051354 + 158329674399744 * t by omega,
      show 89 + 1296 * (7301 + 1099511627776 * t) = 9462185 + 1424967069597696 * t by omega]
  exact (label hp (ray_survivor2433_left t)).trans (label hp (ray_survivor2433_right t)).symm

theorem coveredAdj_2433 : CoveredAdj 2433 := by unfold CoveredAdj; omega

/-- Survivor ray: j=102756, k=308270+2^42t, clock a=46, odd 26/24. -/

theorem ray_survivor102756_left (t : Nat) :
    collatzStep^[46] (44390890 + 633318697598976 * t) = 1603496 + 22876792454961 * t :=
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (44390890 + 633318697598976 * t) = 22195445 + 316659348799488 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (22195445 + 316659348799488 * t) = 33293168 + 474989023199232 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (33293168 + 474989023199232 * t) = 16646584 + 237494511599616 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (16646584 + 237494511599616 * t) = 8323292 + 118747255799808 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (8323292 + 118747255799808 * t) = 4161646 + 59373627899904 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4161646 + 59373627899904 * t) = 2080823 + 29686813949952 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2080823 + 29686813949952 * t) = 3121235 + 44530220924928 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3121235 + 44530220924928 * t) = 4681853 + 66795331387392 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4681853 + 66795331387392 * t) = 7022780 + 100192997081088 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (7022780 + 100192997081088 * t) = 3511390 + 50096498540544 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3511390 + 50096498540544 * t) = 1755695 + 25048249270272 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1755695 + 25048249270272 * t) = 2633543 + 37572373905408 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2633543 + 37572373905408 * t) = 3950315 + 56358560858112 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3950315 + 56358560858112 * t) = 5925473 + 84537841287168 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (5925473 + 84537841287168 * t) = 8888210 + 126806761930752 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (8888210 + 126806761930752 * t) = 4444105 + 63403380965376 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4444105 + 63403380965376 * t) = 6666158 + 95105071448064 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (6666158 + 95105071448064 * t) = 3333079 + 47552535724032 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3333079 + 47552535724032 * t) = 4999619 + 71328803586048 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4999619 + 71328803586048 * t) = 7499429 + 106993205379072 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (7499429 + 106993205379072 * t) = 11249144 + 160489808068608 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (11249144 + 160489808068608 * t) = 5624572 + 80244904034304 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (5624572 + 80244904034304 * t) = 2812286 + 40122452017152 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2812286 + 40122452017152 * t) = 1406143 + 20061226008576 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1406143 + 20061226008576 * t) = 2109215 + 30091839012864 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2109215 + 30091839012864 * t) = 3163823 + 45137758519296 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3163823 + 45137758519296 * t) = 4745735 + 67706637778944 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4745735 + 67706637778944 * t) = 7118603 + 101559956668416 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (7118603 + 101559956668416 * t) = 10677905 + 152339935002624 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (10677905 + 152339935002624 * t) = 16016858 + 228509902503936 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (16016858 + 228509902503936 * t) = 8008429 + 114254951251968 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (8008429 + 114254951251968 * t) = 12012644 + 171382426877952 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (12012644 + 171382426877952 * t) = 6006322 + 85691213438976 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (6006322 + 85691213438976 * t) = 3003161 + 42845606719488 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3003161 + 42845606719488 * t) = 4504742 + 64268410079232 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4504742 + 64268410079232 * t) = 2252371 + 32134205039616 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2252371 + 32134205039616 * t) = 3378557 + 48201307559424 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3378557 + 48201307559424 * t) = 5067836 + 72301961339136 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (5067836 + 72301961339136 * t) = 2533918 + 36150980669568 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2533918 + 36150980669568 * t) = 1266959 + 18075490334784 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1266959 + 18075490334784 * t) = 1900439 + 27113235502176 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1900439 + 27113235502176 * t) = 2850659 + 40669853253264 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2850659 + 40669853253264 * t) = 4275989 + 61004779879896 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4275989 + 61004779879896 * t) = 6413984 + 91507169819844 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (6413984 + 91507169819844 * t) = 3206992 + 45753584909922 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3206992 + 45753584909922 * t) = 1603496 + 22876792454961 * t) (rfl)))))))))))))))))))))))))))))))))))))))))))))))

theorem ray_survivor102756_right (t : Nat) :
    collatzStep^[46] (399518009 + 5699868278390784 * t) = 1603496 + 22876792454961 * t :=
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (399518009 + 5699868278390784 * t) = 599277014 + 8549802417586176 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (599277014 + 8549802417586176 * t) = 299638507 + 4274901208793088 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (299638507 + 4274901208793088 * t) = 449457761 + 6412351813189632 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (449457761 + 6412351813189632 * t) = 674186642 + 9618527719784448 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (674186642 + 9618527719784448 * t) = 337093321 + 4809263859892224 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (337093321 + 4809263859892224 * t) = 505639982 + 7213895789838336 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (505639982 + 7213895789838336 * t) = 252819991 + 3606947894919168 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (252819991 + 3606947894919168 * t) = 379229987 + 5410421842378752 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (379229987 + 5410421842378752 * t) = 568844981 + 8115632763568128 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (568844981 + 8115632763568128 * t) = 853267472 + 12173449145352192 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (853267472 + 12173449145352192 * t) = 426633736 + 6086724572676096 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (426633736 + 6086724572676096 * t) = 213316868 + 3043362286338048 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (213316868 + 3043362286338048 * t) = 106658434 + 1521681143169024 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (106658434 + 1521681143169024 * t) = 53329217 + 760840571584512 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (53329217 + 760840571584512 * t) = 79993826 + 1141260857376768 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (79993826 + 1141260857376768 * t) = 39996913 + 570630428688384 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (39996913 + 570630428688384 * t) = 59995370 + 855945643032576 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (59995370 + 855945643032576 * t) = 29997685 + 427972821516288 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (29997685 + 427972821516288 * t) = 44996528 + 641959232274432 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (44996528 + 641959232274432 * t) = 22498264 + 320979616137216 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (22498264 + 320979616137216 * t) = 11249132 + 160489808068608 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (11249132 + 160489808068608 * t) = 5624566 + 80244904034304 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (5624566 + 80244904034304 * t) = 2812283 + 40122452017152 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2812283 + 40122452017152 * t) = 4218425 + 60183678025728 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4218425 + 60183678025728 * t) = 6327638 + 90275517038592 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (6327638 + 90275517038592 * t) = 3163819 + 45137758519296 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3163819 + 45137758519296 * t) = 4745729 + 67706637778944 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4745729 + 67706637778944 * t) = 7118594 + 101559956668416 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (7118594 + 101559956668416 * t) = 3559297 + 50779978334208 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3559297 + 50779978334208 * t) = 5338946 + 76169967501312 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (5338946 + 76169967501312 * t) = 2669473 + 38084983750656 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2669473 + 38084983750656 * t) = 4004210 + 57127475625984 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4004210 + 57127475625984 * t) = 2002105 + 28563737812992 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2002105 + 28563737812992 * t) = 3003158 + 42845606719488 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3003158 + 42845606719488 * t) = 1501579 + 21422803359744 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1501579 + 21422803359744 * t) = 2252369 + 32134205039616 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2252369 + 32134205039616 * t) = 3378554 + 48201307559424 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3378554 + 48201307559424 * t) = 1689277 + 24100653779712 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1689277 + 24100653779712 * t) = 2533916 + 36150980669568 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2533916 + 36150980669568 * t) = 1266958 + 18075490334784 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1266958 + 18075490334784 * t) = 633479 + 9037745167392 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (633479 + 9037745167392 * t) = 950219 + 13556617751088 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (950219 + 13556617751088 * t) = 1425329 + 20334926626632 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1425329 + 20334926626632 * t) = 2137994 + 30502389939948 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2137994 + 30502389939948 * t) = 1068997 + 15251194969974 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1068997 + 15251194969974 * t) = 1603496 + 22876792454961 * t) (rfl)))))))))))))))))))))))))))))))))))))))))))))))

theorem profile_survivor102756 {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : Nat) :
    Profile P (308270 + 4398046511104 * t) := by
  unfold Profile
  rw [show 10 + 144 * (308270 + 4398046511104 * t) = 44390890 + 633318697598976 * t by omega,
      show 89 + 1296 * (308270 + 4398046511104 * t) = 399518009 + 5699868278390784 * t by omega]
  exact (label hp (ray_survivor102756_left t)).trans (label hp (ray_survivor102756_right t)).symm

theorem coveredAdj_102756 : CoveredAdj 102756 := by unfold CoveredAdj; omega

/-- Survivor ray: j=71488, k=214466+2^44t, clock a=48, odd 24/22. -/

theorem ray_survivor71488_left (t : Nat) :
    collatzStep^[48] (30883114 + 2533274790395904 * t) = 30989 + 2541865828329 * t :=
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (30883114 + 2533274790395904 * t) = 15441557 + 1266637395197952 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (15441557 + 1266637395197952 * t) = 23162336 + 1899956092796928 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (23162336 + 1899956092796928 * t) = 11581168 + 949978046398464 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (11581168 + 949978046398464 * t) = 5790584 + 474989023199232 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (5790584 + 474989023199232 * t) = 2895292 + 237494511599616 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2895292 + 237494511599616 * t) = 1447646 + 118747255799808 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1447646 + 118747255799808 * t) = 723823 + 59373627899904 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (723823 + 59373627899904 * t) = 1085735 + 89060441849856 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1085735 + 89060441849856 * t) = 1628603 + 133590662774784 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1628603 + 133590662774784 * t) = 2442905 + 200385994162176 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2442905 + 200385994162176 * t) = 3664358 + 300578991243264 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3664358 + 300578991243264 * t) = 1832179 + 150289495621632 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1832179 + 150289495621632 * t) = 2748269 + 225434243432448 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2748269 + 225434243432448 * t) = 4122404 + 338151365148672 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4122404 + 338151365148672 * t) = 2061202 + 169075682574336 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2061202 + 169075682574336 * t) = 1030601 + 84537841287168 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1030601 + 84537841287168 * t) = 1545902 + 126806761930752 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1545902 + 126806761930752 * t) = 772951 + 63403380965376 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (772951 + 63403380965376 * t) = 1159427 + 95105071448064 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1159427 + 95105071448064 * t) = 1739141 + 142657607172096 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1739141 + 142657607172096 * t) = 2608712 + 213986410758144 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2608712 + 213986410758144 * t) = 1304356 + 106993205379072 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1304356 + 106993205379072 * t) = 652178 + 53496602689536 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (652178 + 53496602689536 * t) = 326089 + 26748301344768 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (326089 + 26748301344768 * t) = 489134 + 40122452017152 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (489134 + 40122452017152 * t) = 244567 + 20061226008576 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (244567 + 20061226008576 * t) = 366851 + 30091839012864 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (366851 + 30091839012864 * t) = 550277 + 45137758519296 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (550277 + 45137758519296 * t) = 825416 + 67706637778944 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (825416 + 67706637778944 * t) = 412708 + 33853318889472 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (412708 + 33853318889472 * t) = 206354 + 16926659444736 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (206354 + 16926659444736 * t) = 103177 + 8463329722368 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (103177 + 8463329722368 * t) = 154766 + 12694994583552 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (154766 + 12694994583552 * t) = 77383 + 6347497291776 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (77383 + 6347497291776 * t) = 116075 + 9521245937664 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (116075 + 9521245937664 * t) = 174113 + 14281868906496 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (174113 + 14281868906496 * t) = 261170 + 21422803359744 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (261170 + 21422803359744 * t) = 130585 + 10711401679872 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (130585 + 10711401679872 * t) = 195878 + 16067102519808 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (195878 + 16067102519808 * t) = 97939 + 8033551259904 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (97939 + 8033551259904 * t) = 146909 + 12050326889856 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (146909 + 12050326889856 * t) = 220364 + 18075490334784 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (220364 + 18075490334784 * t) = 110182 + 9037745167392 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (110182 + 9037745167392 * t) = 55091 + 4518872583696 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (55091 + 4518872583696 * t) = 82637 + 6778308875544 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (82637 + 6778308875544 * t) = 123956 + 10167463313316 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (123956 + 10167463313316 * t) = 61978 + 5083731656658 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (61978 + 5083731656658 * t) = 30989 + 2541865828329 * t) (rfl)))))))))))))))))))))))))))))))))))))))))))))))))

theorem ray_survivor71488_right (t : Nat) :
    collatzStep^[48] (277948025 + 22799473113563136 * t) = 30989 + 2541865828329 * t :=
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (277948025 + 22799473113563136 * t) = 416922038 + 34199209670344704 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (416922038 + 34199209670344704 * t) = 208461019 + 17099604835172352 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (208461019 + 17099604835172352 * t) = 312691529 + 25649407252758528 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (312691529 + 25649407252758528 * t) = 469037294 + 38474110879137792 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (469037294 + 38474110879137792 * t) = 234518647 + 19237055439568896 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (234518647 + 19237055439568896 * t) = 351777971 + 28855583159353344 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (351777971 + 28855583159353344 * t) = 527666957 + 43283374739030016 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (527666957 + 43283374739030016 * t) = 791500436 + 64925062108545024 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (791500436 + 64925062108545024 * t) = 395750218 + 32462531054272512 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (395750218 + 32462531054272512 * t) = 197875109 + 16231265527136256 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (197875109 + 16231265527136256 * t) = 296812664 + 24346898290704384 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (296812664 + 24346898290704384 * t) = 148406332 + 12173449145352192 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (148406332 + 12173449145352192 * t) = 74203166 + 6086724572676096 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (74203166 + 6086724572676096 * t) = 37101583 + 3043362286338048 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (37101583 + 3043362286338048 * t) = 55652375 + 4565043429507072 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (55652375 + 4565043429507072 * t) = 83478563 + 6847565144260608 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (83478563 + 6847565144260608 * t) = 125217845 + 10271347716390912 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (125217845 + 10271347716390912 * t) = 187826768 + 15407021574586368 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (187826768 + 15407021574586368 * t) = 93913384 + 7703510787293184 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (93913384 + 7703510787293184 * t) = 46956692 + 3851755393646592 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (46956692 + 3851755393646592 * t) = 23478346 + 1925877696823296 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (23478346 + 1925877696823296 * t) = 11739173 + 962938848411648 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (11739173 + 962938848411648 * t) = 17608760 + 1444408272617472 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (17608760 + 1444408272617472 * t) = 8804380 + 722204136308736 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (8804380 + 722204136308736 * t) = 4402190 + 361102068154368 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4402190 + 361102068154368 * t) = 2201095 + 180551034077184 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2201095 + 180551034077184 * t) = 3301643 + 270826551115776 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3301643 + 270826551115776 * t) = 4952465 + 406239826673664 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4952465 + 406239826673664 * t) = 7428698 + 609359740010496 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (7428698 + 609359740010496 * t) = 3714349 + 304679870005248 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3714349 + 304679870005248 * t) = 5571524 + 457019805007872 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (5571524 + 457019805007872 * t) = 2785762 + 228509902503936 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2785762 + 228509902503936 * t) = 1392881 + 114254951251968 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1392881 + 114254951251968 * t) = 2089322 + 171382426877952 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2089322 + 171382426877952 * t) = 1044661 + 85691213438976 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1044661 + 85691213438976 * t) = 1566992 + 128536820158464 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1566992 + 128536820158464 * t) = 783496 + 64268410079232 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (783496 + 64268410079232 * t) = 391748 + 32134205039616 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (391748 + 32134205039616 * t) = 195874 + 16067102519808 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (195874 + 16067102519808 * t) = 97937 + 8033551259904 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (97937 + 8033551259904 * t) = 146906 + 12050326889856 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (146906 + 12050326889856 * t) = 73453 + 6025163444928 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (73453 + 6025163444928 * t) = 110180 + 9037745167392 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (110180 + 9037745167392 * t) = 55090 + 4518872583696 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (55090 + 4518872583696 * t) = 27545 + 2259436291848 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (27545 + 2259436291848 * t) = 41318 + 3389154437772 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (41318 + 3389154437772 * t) = 20659 + 1694577218886 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (20659 + 1694577218886 * t) = 30989 + 2541865828329 * t) (rfl)))))))))))))))))))))))))))))))))))))))))))))))))

theorem profile_survivor71488 {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : Nat) :
    Profile P (214466 + 17592186044416 * t) := by
  unfold Profile
  rw [show 10 + 144 * (214466 + 17592186044416 * t) = 30883114 + 2533274790395904 * t by omega,
      show 89 + 1296 * (214466 + 17592186044416 * t) = 277948025 + 22799473113563136 * t by omega]
  exact (label hp (ray_survivor71488_left t)).trans (label hp (ray_survivor71488_right t)).symm

theorem coveredAdj_71488 : CoveredAdj 71488 := by unfold CoveredAdj; omega

/-- Survivor ray: j=219664, k=658994+2^45t, clock a=49, odd 24/22. -/

theorem ray_survivor219664_left (t : Nat) :
    collatzStep^[49] (94895146 + 5066549580791808 * t) = 47609 + 2541865828329 * t :=
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (94895146 + 5066549580791808 * t) = 47447573 + 2533274790395904 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (47447573 + 2533274790395904 * t) = 71171360 + 3799912185593856 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (71171360 + 3799912185593856 * t) = 35585680 + 1899956092796928 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (35585680 + 1899956092796928 * t) = 17792840 + 949978046398464 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (17792840 + 949978046398464 * t) = 8896420 + 474989023199232 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (8896420 + 474989023199232 * t) = 4448210 + 237494511599616 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4448210 + 237494511599616 * t) = 2224105 + 118747255799808 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2224105 + 118747255799808 * t) = 3336158 + 178120883699712 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3336158 + 178120883699712 * t) = 1668079 + 89060441849856 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1668079 + 89060441849856 * t) = 2502119 + 133590662774784 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2502119 + 133590662774784 * t) = 3753179 + 200385994162176 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3753179 + 200385994162176 * t) = 5629769 + 300578991243264 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (5629769 + 300578991243264 * t) = 8444654 + 450868486864896 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (8444654 + 450868486864896 * t) = 4222327 + 225434243432448 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4222327 + 225434243432448 * t) = 6333491 + 338151365148672 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (6333491 + 338151365148672 * t) = 9500237 + 507227047723008 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (9500237 + 507227047723008 * t) = 14250356 + 760840571584512 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (14250356 + 760840571584512 * t) = 7125178 + 380420285792256 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (7125178 + 380420285792256 * t) = 3562589 + 190210142896128 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3562589 + 190210142896128 * t) = 5343884 + 285315214344192 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (5343884 + 285315214344192 * t) = 2671942 + 142657607172096 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2671942 + 142657607172096 * t) = 1335971 + 71328803586048 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1335971 + 71328803586048 * t) = 2003957 + 106993205379072 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2003957 + 106993205379072 * t) = 3005936 + 160489808068608 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3005936 + 160489808068608 * t) = 1502968 + 80244904034304 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1502968 + 80244904034304 * t) = 751484 + 40122452017152 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (751484 + 40122452017152 * t) = 375742 + 20061226008576 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (375742 + 20061226008576 * t) = 187871 + 10030613004288 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (187871 + 10030613004288 * t) = 281807 + 15045919506432 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (281807 + 15045919506432 * t) = 422711 + 22568879259648 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (422711 + 22568879259648 * t) = 634067 + 33853318889472 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (634067 + 33853318889472 * t) = 951101 + 50779978334208 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (951101 + 50779978334208 * t) = 1426652 + 76169967501312 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1426652 + 76169967501312 * t) = 713326 + 38084983750656 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (713326 + 38084983750656 * t) = 356663 + 19042491875328 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (356663 + 19042491875328 * t) = 534995 + 28563737812992 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (534995 + 28563737812992 * t) = 802493 + 42845606719488 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (802493 + 42845606719488 * t) = 1203740 + 64268410079232 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1203740 + 64268410079232 * t) = 601870 + 32134205039616 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (601870 + 32134205039616 * t) = 300935 + 16067102519808 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (300935 + 16067102519808 * t) = 451403 + 24100653779712 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (451403 + 24100653779712 * t) = 677105 + 36150980669568 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (677105 + 36150980669568 * t) = 1015658 + 54226471004352 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1015658 + 54226471004352 * t) = 507829 + 27113235502176 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (507829 + 27113235502176 * t) = 761744 + 40669853253264 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (761744 + 40669853253264 * t) = 380872 + 20334926626632 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (380872 + 20334926626632 * t) = 190436 + 10167463313316 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (190436 + 10167463313316 * t) = 95218 + 5083731656658 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (95218 + 5083731656658 * t) = 47609 + 2541865828329 * t) (rfl))))))))))))))))))))))))))))))))))))))))))))))))))

theorem ray_survivor219664_right (t : Nat) :
    collatzStep^[49] (854056313 + 45598946227126272 * t) = 47609 + 2541865828329 * t :=
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (854056313 + 45598946227126272 * t) = 1281084470 + 68398419340689408 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1281084470 + 68398419340689408 * t) = 640542235 + 34199209670344704 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (640542235 + 34199209670344704 * t) = 960813353 + 51298814505517056 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (960813353 + 51298814505517056 * t) = 1441220030 + 76948221758275584 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1441220030 + 76948221758275584 * t) = 720610015 + 38474110879137792 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (720610015 + 38474110879137792 * t) = 1080915023 + 57711166318706688 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1080915023 + 57711166318706688 * t) = 1621372535 + 86566749478060032 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1621372535 + 86566749478060032 * t) = 2432058803 + 129850124217090048 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2432058803 + 129850124217090048 * t) = 3648088205 + 194775186325635072 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3648088205 + 194775186325635072 * t) = 5472132308 + 292162779488452608 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (5472132308 + 292162779488452608 * t) = 2736066154 + 146081389744226304 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2736066154 + 146081389744226304 * t) = 1368033077 + 73040694872113152 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1368033077 + 73040694872113152 * t) = 2052049616 + 109561042308169728 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2052049616 + 109561042308169728 * t) = 1026024808 + 54780521154084864 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1026024808 + 54780521154084864 * t) = 513012404 + 27390260577042432 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (513012404 + 27390260577042432 * t) = 256506202 + 13695130288521216 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (256506202 + 13695130288521216 * t) = 128253101 + 6847565144260608 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (128253101 + 6847565144260608 * t) = 192379652 + 10271347716390912 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (192379652 + 10271347716390912 * t) = 96189826 + 5135673858195456 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (96189826 + 5135673858195456 * t) = 48094913 + 2567836929097728 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (48094913 + 2567836929097728 * t) = 72142370 + 3851755393646592 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (72142370 + 3851755393646592 * t) = 36071185 + 1925877696823296 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (36071185 + 1925877696823296 * t) = 54106778 + 2888816545234944 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (54106778 + 2888816545234944 * t) = 27053389 + 1444408272617472 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (27053389 + 1444408272617472 * t) = 40580084 + 2166612408926208 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (40580084 + 2166612408926208 * t) = 20290042 + 1083306204463104 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (20290042 + 1083306204463104 * t) = 10145021 + 541653102231552 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (10145021 + 541653102231552 * t) = 15217532 + 812479653347328 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (15217532 + 812479653347328 * t) = 7608766 + 406239826673664 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (7608766 + 406239826673664 * t) = 3804383 + 203119913336832 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (3804383 + 203119913336832 * t) = 5706575 + 304679870005248 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (5706575 + 304679870005248 * t) = 8559863 + 457019805007872 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (8559863 + 457019805007872 * t) = 12839795 + 685529707511808 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (12839795 + 685529707511808 * t) = 19259693 + 1028294561267712 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (19259693 + 1028294561267712 * t) = 28889540 + 1542441841901568 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (28889540 + 1542441841901568 * t) = 14444770 + 771220920950784 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (14444770 + 771220920950784 * t) = 7222385 + 385610460475392 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (7222385 + 385610460475392 * t) = 10833578 + 578415690713088 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (10833578 + 578415690713088 * t) = 5416789 + 289207845356544 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (5416789 + 289207845356544 * t) = 8125184 + 433811768034816 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (8125184 + 433811768034816 * t) = 4062592 + 216905884017408 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (4062592 + 216905884017408 * t) = 2031296 + 108452942008704 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (2031296 + 108452942008704 * t) = 1015648 + 54226471004352 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (1015648 + 54226471004352 * t) = 507824 + 27113235502176 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (507824 + 27113235502176 * t) = 253912 + 13556617751088 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (253912 + 13556617751088 * t) = 126956 + 6778308875544 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (126956 + 6778308875544 * t) = 63478 + 3389154437772 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (63478 + 3389154437772 * t) = 31739 + 1694577218886 * t)
    (iterStep (by unfold collatzStep; split <;> omega : collatzStep (31739 + 1694577218886 * t) = 47609 + 2541865828329 * t) (rfl))))))))))))))))))))))))))))))))))))))))))))))))))

theorem profile_survivor219664 {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : Nat) :
    Profile P (658994 + 35184372088832 * t) := by
  unfold Profile
  rw [show 10 + 144 * (658994 + 35184372088832 * t) = 94895146 + 5066549580791808 * t by omega,
      show 89 + 1296 * (658994 + 35184372088832 * t) = 854056313 + 45598946227126272 * t by omega]
  exact (label hp (ray_survivor219664_left t)).trans (label hp (ray_survivor219664_right t)).symm

theorem coveredAdj_219664 : CoveredAdj 219664 := by unfold CoveredAdj; omega

#print axioms triple_step_universal
#print axioms ray_necessary
#print axioms no_meet_after_cycle
#print axioms profile_survivor38656
#print axioms profile_survivor219664
