/- Affine license rigidity: exact wall for parity-uniform affine
   licenses of Profile214, plus two inverse self-similar fracture
   reductions among the 193 never-ray survivors.

   Backwards shape: a uniform license for the 193 must join the
   affine families L(k)=10+144k, R(k)=89+1296k (k = r + 2^m t)
   to a licensed relation. Every such affine join, at ANY clock
   pair (a,b), forces a = b and an exact odd-count difference
   determined by the relation (ray 2, self-similar 0, triple 1,
   inverse-triple 3, inverse-self-similar 4). Census (check.py):
   191/193 never-ray survivors admit no licensed affine defect
   join at any clock or modulus; the other two reduce exactly
   Profile(k) <-> Profile(k'), k' << k. No Collatz / Residual11 /
   StepOn / discharge claim. Core-only, no imports. -/
namespace AffineRigidity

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

/-- Positive side, concrete: any-clock meet licenses that `k`.
    Uniformity over the family is the wall, not the meet. -/
theorem profile_of_meet {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) {k a b y : Nat}
    (hL : collatzStep^[a] (10 + 144 * k) = y)
    (hR : collatzStep^[b] (89 + 1296 * k) = y) :
    Profile P k :=
  (label hp hL).trans (label hp hR).symm

/-- Inverse self-similar fracture: if at one clock the left orbit
    lands on the gate image `9y-1` of the right orbit's landing
    point `y = 10 + 144k'`, then Profile(k) <-> Profile(k')
    exactly. Fine rank (k') drops while coarse values rise. -/
theorem profile_iff_of_inv_selfsim {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) {k k' a : Nat}
    (hL : collatzStep^[a] (10 + 144 * k) = 9 * (10 + 144 * k') - 1)
    (hR : collatzStep^[a] (89 + 1296 * k) = 10 + 144 * k') :
    Profile P k ↔ Profile P k' := by
  have e1 : P (10 + 144 * k) ↔ P (9 * (10 + 144 * k') - 1) := label hp hL
  have e2 : P (89 + 1296 * k) ↔ P (10 + 144 * k') := label hp hR
  have e3 : 9 * (10 + 144 * k') - 1 = 89 + 1296 * k' := by omega
  unfold Profile
  rw [e3] at e1
  constructor
  · intro h; exact e2.symm.trans (h.symm.trans e1)
  · intro h; exact e1.trans (h.symm.trans e2.symm)

/-- Difference formula: equal parity patterns give exact affine
    transport of differences, `2^a (T^a x - T^a y) = 3^o (x - y)`. -/
theorem diff_formula : ∀ (a x y : Nat),
    (∀ i, i < a → (collatzStep^[i] x) % 2 = (collatzStep^[i] y) % 2) →
    (2 : Int) ^ a * ((collatzStep^[a] x : Int) - (collatzStep^[a] y : Int))
      = (3 : Int) ^ (oddCount x a) * ((x : Int) - (y : Int))
  | 0, x, y, _ => by simp [Function.iterate, oddCount]
  | a + 1, x, y, hpat => by
      have h0 : x % 2 = y % 2 := hpat 0 (by omega)
      have hpat' : ∀ i, i < a →
          (collatzStep^[i] (collatzStep x)) % 2
            = (collatzStep^[i] (collatzStep y)) % 2 := by
        intro i hi
        have h := hpat (i + 1) (by omega)
        rwa [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
      have ih := diff_formula a (collatzStep x) (collatzStep y) hpat'
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      have hoc : oddCount x (a + 1)
          = (if x % 2 = 0 then 0 else 1) + oddCount (collatzStep x) a := rfl
      rw [hoc]
      have e1 : (2 : Int) ^ (a + 1) = 2 * (2 : Int) ^ a := by
        rw [show a + 1 = a.succ from rfl, Int.pow_succ]; omega
      by_cases hx : x % 2 = 0
      · have hy : y % 2 = 0 := by omega
        have hsx : collatzStep x = x / 2 := by simp [collatzStep, hx]
        have hsy : collatzStep y = y / 2 := by simp [collatzStep, hy]
        rw [hsx, hsy] at ih ⊢
        rw [show (if x % 2 = 0 then 0 else 1) = 0 from by simp [hx]]
        rw [e1]
        simp only [Nat.zero_add]
        have h2 : 2 * (((x / 2 : Nat) : Int) - ((y / 2 : Nat) : Int))
            = (x : Int) - (y : Int) := by
          have hx2 : (x : Int) = 2 * ((x / 2 : Nat) : Int) := by
            have h := Nat.div_add_mod x 2; omega
          have hy2 : (y : Int) = 2 * ((y / 2 : Nat) : Int) := by
            have h := Nat.div_add_mod y 2; omega
          omega
        -- goal is linear in atoms (2^a * diff) and (3^o * diff) given ih, h2
        have key : (2 : Int) * ((2 : Int) ^ a
            * ((collatzStep^[a] (x / 2) : Int)
              - (collatzStep^[a] (y / 2) : Int)))
            = (3 : Int) ^ (oddCount (x / 2) a)
              * (2 * (((x / 2 : Nat) : Int) - ((y / 2 : Nat) : Int))) := by
          have h := ih
          -- both sides are linear combinations of the atom in ih
          generalize (2 : Int) ^ a
              * ((collatzStep^[a] (x / 2) : Int)
                - (collatzStep^[a] (y / 2) : Int)) = A at h ⊢
          generalize (3 : Int) ^ (oddCount (x / 2) a) = B at h ⊢
          have hdist : B * (2 * (((x / 2 : Nat) : Int) - ((y / 2 : Nat) : Int)))
              = 2 * (B * (((x / 2 : Nat) : Int) - ((y / 2 : Nat) : Int))) := by
            ac_rfl
          omega
        rw [h2] at key
        have hassoc : 2 * (2 : Int) ^ a
            * ((collatzStep^[a] (x / 2) : Int)
              - (collatzStep^[a] (y / 2) : Int))
            = 2 * ((2 : Int) ^ a
              * ((collatzStep^[a] (x / 2) : Int)
                - (collatzStep^[a] (y / 2) : Int))) := by ac_rfl
        rw [hassoc]
        generalize (2 : Int) ^ a
            * ((collatzStep^[a] (x / 2) : Int)
              - (collatzStep^[a] (y / 2) : Int)) = A at key ⊢
        omega
      · have hy : y % 2 ≠ 0 := by omega
        have hsx : collatzStep x = (3 * x + 1) / 2 := by simp [collatzStep, hx]
        have hsy : collatzStep y = (3 * y + 1) / 2 := by simp [collatzStep, hy]
        rw [hsx, hsy] at ih ⊢
        rw [show (if x % 2 = 0 then 0 else 1) = 1 from by simp [hx]]
        rw [e1]
        have e2 : (3 : Int) ^ (1 + oddCount ((3 * x + 1) / 2) a)
            = 3 * (3 : Int) ^ (oddCount ((3 * x + 1) / 2) a) := by
          rw [show 1 + oddCount ((3 * x + 1) / 2) a
              = (oddCount ((3 * x + 1) / 2) a).succ from by omega, Int.pow_succ]
          omega
        rw [e2]
        have h2 : 2 * ((((3 * x + 1) / 2 : Nat) : Int)
            - (((3 * y + 1) / 2 : Nat) : Int))
            = 3 * ((x : Int) - (y : Int)) := by
          have hx2 : ((3 * x + 1 : Nat) : Int)
              = 2 * (((3 * x + 1) / 2 : Nat) : Int) := by
            have h := Nat.div_add_mod (3 * x + 1) 2; omega
          have hy2 : ((3 * y + 1 : Nat) : Int)
              = 2 * (((3 * y + 1) / 2 : Nat) : Int) := by
            have h := Nat.div_add_mod (3 * y + 1) 2; omega
          simp at hx2 hy2
          omega
        have key : (2 : Int) * ((2 : Int) ^ a
            * ((collatzStep^[a] ((3 * x + 1) / 2) : Int)
              - (collatzStep^[a] ((3 * y + 1) / 2) : Int)))
            = (3 : Int) ^ (oddCount ((3 * x + 1) / 2) a)
              * (2 * ((((3 * x + 1) / 2 : Nat) : Int)
                - (((3 * y + 1) / 2 : Nat) : Int))) := by
          have h := ih
          generalize (2 : Int) ^ a
              * ((collatzStep^[a] ((3 * x + 1) / 2) : Int)
                - (collatzStep^[a] ((3 * y + 1) / 2) : Int)) = A at h ⊢
          generalize (3 : Int) ^ (oddCount ((3 * x + 1) / 2) a) = B at h ⊢
          have hdist : B * (2 * ((((3 * x + 1) / 2 : Nat) : Int)
                - (((3 * y + 1) / 2 : Nat) : Int)))
              = 2 * (B * ((((3 * x + 1) / 2 : Nat) : Int)
                - (((3 * y + 1) / 2 : Nat) : Int))) := by
            ac_rfl
          omega
        rw [h2] at key
        have hassoc : 2 * (2 : Int) ^ a
            * ((collatzStep^[a] ((3 * x + 1) / 2) : Int)
              - (collatzStep^[a] ((3 * y + 1) / 2) : Int))
            = 2 * ((2 : Int) ^ a
              * ((collatzStep^[a] ((3 * x + 1) / 2) : Int)
                - (collatzStep^[a] ((3 * y + 1) / 2) : Int))) := by ac_rfl
        rw [hassoc]
        generalize (2 : Int) ^ a
            * ((collatzStep^[a] ((3 * x + 1) / 2) : Int)
              - (collatzStep^[a] ((3 * y + 1) / 2) : Int)) = A at key ⊢
        generalize (3 : Int) ^ (oddCount ((3 * x + 1) / 2) a) = B at key ⊢
        have hdist2 : B * (3 * ((x : Int) - (y : Int)))
            = 3 * B * ((x : Int) - (y : Int)) := by ac_rfl
        omega

/-- `3^p 2^b = 3^q 2^a` forces `p = q` and `a = b` (elementary:
    parity kills unequal 2-exponents, size kills unequal
    3-exponents). -/
theorem pow23_rigid {p q a b : Nat}
    (h : 3 ^ p * 2 ^ b = 3 ^ q * 2 ^ a) : p = q ∧ a = b := by
  have hodd : ∀ n : Nat, (3 ^ n) % 2 = 1 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [Nat.pow_succ]; omega
  have hpos2 : ∀ n : Nat, 0 < 2 ^ n := fun n => Nat.pow_pos (by omega)
  have hab : a = b := by
    by_cases hne : a = b
    · exact hne
    exfalso
    cases Nat.lt_or_gt_of_ne hne with
    | inl hlt =>
      obtain ⟨d, hd⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
      have hpow : 2 ^ b = 2 ^ a * 2 ^ (d + 1) := by
        rw [hd]; exact Nat.pow_add 2 a (d + 1)
      rw [hpow] at h
      have hcan : 3 ^ p * 2 ^ (d + 1) = 3 ^ q :=
        Nat.mul_right_cancel (hpos2 a) (by
          calc (3 ^ p * 2 ^ (d + 1)) * 2 ^ a
              = 3 ^ p * (2 ^ a * 2 ^ (d + 1)) := by ac_rfl
            _ = 3 ^ q * 2 ^ a := h)
      have hev : (3 ^ p * 2 ^ (d + 1)) % 2 = 0 := by
        have hfac : 3 ^ p * 2 ^ (d + 1) = 2 * (3 ^ p * 2 ^ d) := by
          rw [Nat.pow_succ]; ac_rfl
        rw [hfac]; omega
      rw [hcan, hodd q] at hev; omega
    | inr hgt =>
      obtain ⟨d, hd⟩ : ∃ d, a = b + (d + 1) := ⟨a - b - 1, by omega⟩
      have hpow : 2 ^ a = 2 ^ b * 2 ^ (d + 1) := by
        rw [hd]; exact Nat.pow_add 2 b (d + 1)
      rw [hpow] at h
      have hcan : 3 ^ p = 3 ^ q * 2 ^ (d + 1) :=
        Nat.mul_right_cancel (hpos2 b) (by
          calc 3 ^ p * 2 ^ b = 3 ^ q * (2 ^ b * 2 ^ (d + 1)) := h
            _ = (3 ^ q * 2 ^ (d + 1)) * 2 ^ b := by ac_rfl)
      have hev : (3 ^ q * 2 ^ (d + 1)) % 2 = 0 := by
        have hfac : 3 ^ q * 2 ^ (d + 1) = 2 * (3 ^ q * 2 ^ d) := by
          rw [Nat.pow_succ]; ac_rfl
        rw [hfac]; omega
      rw [← hcan, hodd p] at hev; omega
  subst hab
  have hpq : p = q := by
    by_cases hne : p = q
    · exact hne
    exfalso
    have h3ge : ∀ d : Nat, 3 ≤ 3 ^ (d + 1) := by
      intro d
      rw [Nat.pow_succ]
      have : 1 ≤ 3 ^ d := Nat.pow_pos (by omega)
      omega
    cases Nat.lt_or_gt_of_ne hne with
    | inl hlt =>
      obtain ⟨d, hd⟩ : ∃ d, q = p + (d + 1) := ⟨q - p - 1, by omega⟩
      have hpow : 3 ^ q = 3 ^ p * 3 ^ (d + 1) := by
        rw [hd]; exact Nat.pow_add 3 p (d + 1)
      rw [hpow] at h
      have hcan : 2 ^ a = 3 ^ (d + 1) * 2 ^ a :=
        Nat.mul_left_cancel (Nat.pow_pos (by omega : 0 < 3)) (by
          calc 3 ^ p * 2 ^ a = (3 ^ p * 3 ^ (d + 1)) * 2 ^ a := h
            _ = 3 ^ p * (3 ^ (d + 1) * 2 ^ a) := by ac_rfl)
      have hpos := hpos2 a
      have h3 := h3ge d
      have hle : 3 * 2 ^ a ≤ 3 ^ (d + 1) * 2 ^ a :=
        Nat.mul_le_mul_right _ h3
      omega
    | inr hgt =>
      obtain ⟨d, hd⟩ : ∃ d, p = q + (d + 1) := ⟨p - q - 1, by omega⟩
      have hpow : 3 ^ p = 3 ^ q * 3 ^ (d + 1) := by
        rw [hd]; exact Nat.pow_add 3 q (d + 1)
      rw [hpow] at h
      have hcan : 3 ^ (d + 1) * 2 ^ a = 2 ^ a :=
        Nat.mul_left_cancel (Nat.pow_pos (by omega : 0 < 3)) (by
          calc 3 ^ q * (3 ^ (d + 1) * 2 ^ a)
              = (3 ^ q * 3 ^ (d + 1)) * 2 ^ a := by ac_rfl
            _ = 3 ^ q * 2 ^ a := h)
      have hpos := hpos2 a
      have h3 := h3ge d
      have hle : 3 * 2 ^ a ≤ 3 ^ (d + 1) * 2 ^ a :=
        Nat.mul_le_mul_right _ h3
      omega
  exact ⟨hpq, rfl⟩

/-- Coefficient equation for a parity-uniform affine family:
    if `T^a (c0 + c1 (r + 2^m t)) = u + v t` for all `t`, with
    parity pattern constant in `t` and odd count `o` at `t = 1`,
    then `2^a v = 3^o c1 2^m`. -/
theorem coeff_eq {a m r c0 c1 u v o : Nat}
    (hform : ∀ t, collatzStep^[a] (c0 + c1 * (r + 2 ^ m * t)) = u + v * t)
    (hpat : ∀ t i, i < a →
      (collatzStep^[i] (c0 + c1 * (r + 2 ^ m * t))) % 2
        = (collatzStep^[i] (c0 + c1 * r)) % 2)
    (hcount : oddCount (c0 + c1 * (r + 2 ^ m * 1)) a = o) :
    2 ^ a * v = 3 ^ o * (c1 * 2 ^ m) := by
  have hd := diff_formula a (c0 + c1 * (r + 2 ^ m * 1)) (c0 + c1 * r)
    (fun i hi => hpat 1 i hi)
  have h0 := hform 0
  simp only [Nat.mul_zero, Nat.add_zero] at h0
  rw [hform 1, h0, hcount] at hd
  have e : ((u + v * 1 : Nat) : Int) - (u : Int) = (v : Int) := by
    simp; omega
  have e2 : ((c0 + c1 * (r + 2 ^ m * 1) : Nat) : Int)
      - ((c0 + c1 * r : Nat) : Int) = (c1 : Int) * (2 : Int) ^ m := by
    have hcast : ((2 ^ m : Nat) : Int) = (2 : Int) ^ m := by simp
    simp only [Nat.mul_one]
    have : ((c0 + c1 * (r + 2 ^ m) : Nat) : Int)
        = (c0 : Int) + (c1 : Int) * ((r : Int) + (2 : Int) ^ m) := by
      simp [hcast]
    have : ((c0 + c1 * r : Nat) : Int) = (c0 : Int) + (c1 : Int) * (r : Int) := by
      simp
    have hdist : (c1 : Int) * ((r : Int) + (2 : Int) ^ m)
        = (c1 : Int) * (r : Int) + (c1 : Int) * (2 : Int) ^ m :=
      Int.mul_add _ _ _
    omega
  rw [e, e2] at hd
  have hd' : ((2 ^ a * v : Nat) : Int) = ((3 ^ o * (c1 * 2 ^ m) : Nat) : Int) := by
    have h1 : ((2 ^ a * v : Nat) : Int) = (2 : Int) ^ a * (v : Int) := by simp
    have h2 : ((3 ^ o * (c1 * 2 ^ m) : Nat) : Int)
        = (3 : Int) ^ o * ((c1 : Int) * (2 : Int) ^ m) := by simp
    rw [h1, h2]; exact hd
  exact Int.ofNat.inj hd'

/-- Master rigidity from the two coefficient equations. If the
    R-family coefficient is `s` times the L-family coefficient
    (cross-multiplied form `sR * vR = sL * vL` handled by the
    corollaries below via `key`), clocks and odd counts are
    pinned. Stated for the join `vL = vR = v`. -/
theorem affine_join_rigid {a b m r u v oL oR : Nat}
    (hL : ∀ t, collatzStep^[a] (10 + 144 * (r + 2 ^ m * t)) = u + v * t)
    (hR : ∀ t, collatzStep^[b] (89 + 1296 * (r + 2 ^ m * t)) = u + v * t)
    (hpatL : ∀ t i, i < a →
      (collatzStep^[i] (10 + 144 * (r + 2 ^ m * t))) % 2
        = (collatzStep^[i] (10 + 144 * r)) % 2)
    (hpatR : ∀ t i, i < b →
      (collatzStep^[i] (89 + 1296 * (r + 2 ^ m * t))) % 2
        = (collatzStep^[i] (89 + 1296 * r)) % 2)
    (hcL : oddCount (10 + 144 * (r + 2 ^ m * 1)) a = oL)
    (hcR : oddCount (89 + 1296 * (r + 2 ^ m * 1)) b = oR) :
    a = b ∧ oL = oR + 2 := by
  have eL := coeff_eq hL hpatL hcL
  have eR := coeff_eq hR hpatR hcR
  have hmul : (3 ^ oL * 2 ^ b) * (144 * 2 ^ m)
      = (3 ^ (oR + 2) * 2 ^ a) * (144 * 2 ^ m) := by
    have h1 : 2 ^ b * (2 ^ a * v) = 2 ^ a * (2 ^ b * v) := by ac_rfl
    rw [eL, eR] at h1
    have h9 : 3 ^ (oR + 2) = 9 * 3 ^ oR := by
      rw [Nat.pow_add, show (3 : Nat) ^ 2 = 9 from rfl]; ac_rfl
    calc (3 ^ oL * 2 ^ b) * (144 * 2 ^ m)
        = 2 ^ b * (3 ^ oL * (144 * 2 ^ m)) := by ac_rfl
      _ = 2 ^ a * (3 ^ oR * (1296 * 2 ^ m)) := h1
      _ = (3 ^ (oR + 2) * 2 ^ a) * (144 * 2 ^ m) := by
          rw [h9, show (1296 : Nat) = 9 * 144 from rfl]; ac_rfl
  have key : 3 ^ oL * 2 ^ b = 3 ^ (oR + 2) * 2 ^ a :=
    Nat.mul_right_cancel (by
      have : 0 < 2 ^ m := Nat.pow_pos (by omega)
      omega) hmul
  obtain ⟨hp, ha⟩ := pow23_rigid key
  exact ⟨ha, hp⟩

/-- Defect-join rigidity (coefficient interface): given the two
    coefficient equations at clocks `a, b` with family
    coefficients `vL, vR`, a coefficient relation
    `vR = 9 * vL` (self-similar), `vR = 3 * vL` (triple),
    `vL = 3 * vR` (inverse-triple) or `vL = 9 * vR`
    (inverse-self-similar) forces equal clocks and the exact
    odd-count difference `0, 1, 3, 4` respectively. -/
theorem defect_rigid {a b m oL oR vL vR : Nat}
    (eL : 2 ^ a * vL = 3 ^ oL * (144 * 2 ^ m))
    (eR : 2 ^ b * vR = 3 ^ oR * (1296 * 2 ^ m)) :
    (vR = 9 * vL → a = b ∧ oL = oR)
    ∧ (vR = 3 * vL → a = b ∧ oL = oR + 1)
    ∧ (vL = 3 * vR → a = b ∧ oL = oR + 3)
    ∧ (vL = 9 * vR → a = b ∧ oL = oR + 4) := by
  have hpos : 0 < 144 * 2 ^ m := by
    have h : 0 < 2 ^ m := Nat.pow_pos (by omega)
    omega
  -- Each case: multiply coefficient equations to a common
  -- left side, cancel `144 * 2^m`, apply pow23_rigid.
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hv
    have h1 : 9 * (2 ^ b * (2 ^ a * vL)) = 2 ^ a * (2 ^ b * vR) := by
      rw [hv]; ac_rfl
    rw [eL, eR] at h1
    have hmul : (3 ^ oL * 2 ^ b) * (144 * 2 ^ m)
        = (3 ^ oR * 2 ^ a) * (144 * 2 ^ m) := by
      apply Nat.mul_left_cancel (by omega : 0 < 9)
      calc 9 * ((3 ^ oL * 2 ^ b) * (144 * 2 ^ m))
          = 9 * (2 ^ b * (3 ^ oL * (144 * 2 ^ m))) := by ac_rfl
        _ = 2 ^ a * (3 ^ oR * (1296 * 2 ^ m)) := h1
        _ = 9 * ((3 ^ oR * 2 ^ a) * (144 * 2 ^ m)) := by
            rw [show (1296 : Nat) = 9 * 144 from rfl]; ac_rfl
    obtain ⟨hp, ha⟩ := pow23_rigid (Nat.mul_right_cancel hpos hmul)
    exact ⟨ha, hp⟩
  · intro hv
    have h1 : 3 * (2 ^ b * (2 ^ a * vL)) = 2 ^ a * (2 ^ b * vR) := by
      rw [hv]; ac_rfl
    rw [eL, eR] at h1
    have hmul : (3 ^ oL * 2 ^ b) * (144 * 2 ^ m)
        = (3 ^ (oR + 1) * 2 ^ a) * (144 * 2 ^ m) := by
      apply Nat.mul_left_cancel (by omega : 0 < 3)
      have h3 : 3 ^ (oR + 1) = 3 * 3 ^ oR := by
        rw [Nat.pow_succ]; ac_rfl
      calc 3 * ((3 ^ oL * 2 ^ b) * (144 * 2 ^ m))
          = 3 * (2 ^ b * (3 ^ oL * (144 * 2 ^ m))) := by ac_rfl
        _ = 2 ^ a * (3 ^ oR * (1296 * 2 ^ m)) := h1
        _ = 3 * ((3 ^ (oR + 1) * 2 ^ a) * (144 * 2 ^ m)) := by
            rw [h3, show (1296 : Nat) = 9 * 144 from rfl, show (9 : Nat) = 3 * 3 from rfl]; ac_rfl
    obtain ⟨hp, ha⟩ := pow23_rigid (Nat.mul_right_cancel hpos hmul)
    exact ⟨ha, hp⟩
  · intro hv
    have h1 : 2 ^ b * (2 ^ a * vL) = 3 * (2 ^ a * (2 ^ b * vR)) := by
      rw [hv]; ac_rfl
    rw [eL, eR] at h1
    have hmul : (3 ^ oL * 2 ^ b) * (144 * 2 ^ m)
        = (3 ^ (oR + 3) * 2 ^ a) * (144 * 2 ^ m) := by
      have h27 : 3 ^ (oR + 3) = 27 * 3 ^ oR := by
        rw [Nat.pow_add, show (3 : Nat) ^ 3 = 27 from rfl]; ac_rfl
      calc (3 ^ oL * 2 ^ b) * (144 * 2 ^ m)
          = 2 ^ b * (3 ^ oL * (144 * 2 ^ m)) := by ac_rfl
        _ = 3 * (2 ^ a * (3 ^ oR * (1296 * 2 ^ m))) := h1
        _ = (3 ^ (oR + 3) * 2 ^ a) * (144 * 2 ^ m) := by
            rw [h27, show (1296 : Nat) = 9 * 144 from rfl, show (27 : Nat) = 3 * 9 from rfl]; ac_rfl
    obtain ⟨hp, ha⟩ := pow23_rigid (Nat.mul_right_cancel hpos hmul)
    exact ⟨ha, hp⟩
  · intro hv
    have h1 : 2 ^ b * (2 ^ a * vL) = 9 * (2 ^ a * (2 ^ b * vR)) := by
      rw [hv]; ac_rfl
    rw [eL, eR] at h1
    have hmul : (3 ^ oL * 2 ^ b) * (144 * 2 ^ m)
        = (3 ^ (oR + 4) * 2 ^ a) * (144 * 2 ^ m) := by
      have h81 : 3 ^ (oR + 4) = 81 * 3 ^ oR := by
        rw [Nat.pow_add, show (3 : Nat) ^ 4 = 81 from rfl]; ac_rfl
      calc (3 ^ oL * 2 ^ b) * (144 * 2 ^ m)
          = 2 ^ b * (3 ^ oL * (144 * 2 ^ m)) := by ac_rfl
        _ = 9 * (2 ^ a * (3 ^ oR * (1296 * 2 ^ m))) := h1
        _ = (3 ^ (oR + 4) * 2 ^ a) * (144 * 2 ^ m) := by
            rw [h81, show (1296 : Nat) = 9 * 144 from rfl, show (81 : Nat) = 9 * 9 from rfl]; ac_rfl
    obtain ⟨hp, ha⟩ := pow23_rigid (Nat.mul_right_cancel hpos hmul)
    exact ⟨ha, hp⟩

/-- Entry wall: once in the `{1,2}` cycle, never again
    `≡ 10 (mod 144)`; licensed-form conditions are finite. -/
theorem cycle_stays {x : Nat} (hx : x = 1 ∨ x = 2) :
    collatzStep x = 1 ∨ collatzStep x = 2 := by
  cases hx with | inl h => rw [h]; decide | inr h => rw [h]; decide

theorem entry_form_wall {x A a : Nat}
    (hx : collatzStep^[A] x = 1 ∨ collatzStep^[A] x = 2)
    (ha : A ≤ a) :
    collatzStep^[a] x = 1 ∨ collatzStep^[a] x = 2 := by
  obtain ⟨t, ht⟩ : ∃ t, a = A + t := ⟨a - A, by omega⟩
  subst ht
  clear ha
  induction t with
  | zero => simpa [Function.iterate] using hx
  | succ t ih =>
    have hcomm : ∀ (n : Nat) (x : Nat),
        collatzStep^[n + 1] x = collatzStep (collatzStep^[n] x) := by
      intro n
      induction n with
      | zero => intro x; rfl
      | succ n ihn =>
        intro x
        rw [Function.iterate_succ_apply, ihn,
          show collatzStep^[n + 1] x = collatzStep^[n] (collatzStep x) from rfl]
    rw [show A + (t + 1) = (A + t) + 1 from rfl, hcomm]
    exact cycle_stays ih

/-- Concrete inverse self-similar reductions among the 193
    never-ray survivors (census: check.py). Orbit identities by
    exact step chains; reduction via profile_iff_of_inv_selfsim. -/
theorem orbit_182262_left : collatzStep^[68] 78737482 = 360377 :=
  iterStep (by decide : collatzStep 78737482 = 39368741) (iterStep (by decide : collatzStep 39368741 = 59053112) (iterStep (by decide : collatzStep 59053112 = 29526556) (iterStep (by decide : collatzStep 29526556 = 14763278) (iterStep (by decide : collatzStep 14763278 = 7381639) (iterStep (by decide : collatzStep 7381639 = 11072459) (iterStep (by decide : collatzStep 11072459 = 16608689) (iterStep (by decide : collatzStep 16608689 = 24913034) (iterStep (by decide : collatzStep 24913034 = 12456517) (iterStep (by decide : collatzStep 12456517 = 18684776) (iterStep (by decide : collatzStep 18684776 = 9342388) (iterStep (by decide : collatzStep 9342388 = 4671194) (iterStep (by decide : collatzStep 4671194 = 2335597) (iterStep (by decide : collatzStep 2335597 = 3503396) (iterStep (by decide : collatzStep 3503396 = 1751698) (iterStep (by decide : collatzStep 1751698 = 875849) (iterStep (by decide : collatzStep 875849 = 1313774) (iterStep (by decide : collatzStep 1313774 = 656887) (iterStep (by decide : collatzStep 656887 = 985331) (iterStep (by decide : collatzStep 985331 = 1477997) (iterStep (by decide : collatzStep 1477997 = 2216996) (iterStep (by decide : collatzStep 2216996 = 1108498) (iterStep (by decide : collatzStep 1108498 = 554249) (iterStep (by decide : collatzStep 554249 = 831374) (iterStep (by decide : collatzStep 831374 = 415687) (iterStep (by decide : collatzStep 415687 = 623531) (iterStep (by decide : collatzStep 623531 = 935297) (iterStep (by decide : collatzStep 935297 = 1402946) (iterStep (by decide : collatzStep 1402946 = 701473) (iterStep (by decide : collatzStep 701473 = 1052210) (iterStep (by decide : collatzStep 1052210 = 526105) (iterStep (by decide : collatzStep 526105 = 789158) (iterStep (by decide : collatzStep 789158 = 394579) (iterStep (by decide : collatzStep 394579 = 591869) (iterStep (by decide : collatzStep 591869 = 887804) (iterStep (by decide : collatzStep 887804 = 443902) (iterStep (by decide : collatzStep 443902 = 221951) (iterStep (by decide : collatzStep 221951 = 332927) (iterStep (by decide : collatzStep 332927 = 499391) (iterStep (by decide : collatzStep 499391 = 749087) (iterStep (by decide : collatzStep 749087 = 1123631) (iterStep (by decide : collatzStep 1123631 = 1685447) (iterStep (by decide : collatzStep 1685447 = 2528171) (iterStep (by decide : collatzStep 2528171 = 3792257) (iterStep (by decide : collatzStep 3792257 = 5688386) (iterStep (by decide : collatzStep 5688386 = 2844193) (iterStep (by decide : collatzStep 2844193 = 4266290) (iterStep (by decide : collatzStep 4266290 = 2133145) (iterStep (by decide : collatzStep 2133145 = 3199718) (iterStep (by decide : collatzStep 3199718 = 1599859) (iterStep (by decide : collatzStep 1599859 = 2399789) (iterStep (by decide : collatzStep 2399789 = 3599684) (iterStep (by decide : collatzStep 3599684 = 1799842) (iterStep (by decide : collatzStep 1799842 = 899921) (iterStep (by decide : collatzStep 899921 = 1349882) (iterStep (by decide : collatzStep 1349882 = 674941) (iterStep (by decide : collatzStep 674941 = 1012412) (iterStep (by decide : collatzStep 1012412 = 506206) (iterStep (by decide : collatzStep 506206 = 253103) (iterStep (by decide : collatzStep 253103 = 379655) (iterStep (by decide : collatzStep 379655 = 569483) (iterStep (by decide : collatzStep 569483 = 854225) (iterStep (by decide : collatzStep 854225 = 1281338) (iterStep (by decide : collatzStep 1281338 = 640669) (iterStep (by decide : collatzStep 640669 = 961004) (iterStep (by decide : collatzStep 961004 = 480502) (iterStep (by decide : collatzStep 480502 = 240251) (iterStep (by decide : collatzStep 240251 = 360377) (rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem orbit_182262_right : collatzStep^[68] 708637337 = 40042 :=
  iterStep (by decide : collatzStep 708637337 = 1062956006) (iterStep (by decide : collatzStep 1062956006 = 531478003) (iterStep (by decide : collatzStep 531478003 = 797217005) (iterStep (by decide : collatzStep 797217005 = 1195825508) (iterStep (by decide : collatzStep 1195825508 = 597912754) (iterStep (by decide : collatzStep 597912754 = 298956377) (iterStep (by decide : collatzStep 298956377 = 448434566) (iterStep (by decide : collatzStep 448434566 = 224217283) (iterStep (by decide : collatzStep 224217283 = 336325925) (iterStep (by decide : collatzStep 336325925 = 504488888) (iterStep (by decide : collatzStep 504488888 = 252244444) (iterStep (by decide : collatzStep 252244444 = 126122222) (iterStep (by decide : collatzStep 126122222 = 63061111) (iterStep (by decide : collatzStep 63061111 = 94591667) (iterStep (by decide : collatzStep 94591667 = 141887501) (iterStep (by decide : collatzStep 141887501 = 212831252) (iterStep (by decide : collatzStep 212831252 = 106415626) (iterStep (by decide : collatzStep 106415626 = 53207813) (iterStep (by decide : collatzStep 53207813 = 79811720) (iterStep (by decide : collatzStep 79811720 = 39905860) (iterStep (by decide : collatzStep 39905860 = 19952930) (iterStep (by decide : collatzStep 19952930 = 9976465) (iterStep (by decide : collatzStep 9976465 = 14964698) (iterStep (by decide : collatzStep 14964698 = 7482349) (iterStep (by decide : collatzStep 7482349 = 11223524) (iterStep (by decide : collatzStep 11223524 = 5611762) (iterStep (by decide : collatzStep 5611762 = 2805881) (iterStep (by decide : collatzStep 2805881 = 4208822) (iterStep (by decide : collatzStep 4208822 = 2104411) (iterStep (by decide : collatzStep 2104411 = 3156617) (iterStep (by decide : collatzStep 3156617 = 4734926) (iterStep (by decide : collatzStep 4734926 = 2367463) (iterStep (by decide : collatzStep 2367463 = 3551195) (iterStep (by decide : collatzStep 3551195 = 5326793) (iterStep (by decide : collatzStep 5326793 = 7990190) (iterStep (by decide : collatzStep 7990190 = 3995095) (iterStep (by decide : collatzStep 3995095 = 5992643) (iterStep (by decide : collatzStep 5992643 = 8988965) (iterStep (by decide : collatzStep 8988965 = 13483448) (iterStep (by decide : collatzStep 13483448 = 6741724) (iterStep (by decide : collatzStep 6741724 = 3370862) (iterStep (by decide : collatzStep 3370862 = 1685431) (iterStep (by decide : collatzStep 1685431 = 2528147) (iterStep (by decide : collatzStep 2528147 = 3792221) (iterStep (by decide : collatzStep 3792221 = 5688332) (iterStep (by decide : collatzStep 5688332 = 2844166) (iterStep (by decide : collatzStep 2844166 = 1422083) (iterStep (by decide : collatzStep 1422083 = 2133125) (iterStep (by decide : collatzStep 2133125 = 3199688) (iterStep (by decide : collatzStep 3199688 = 1599844) (iterStep (by decide : collatzStep 1599844 = 799922) (iterStep (by decide : collatzStep 799922 = 399961) (iterStep (by decide : collatzStep 399961 = 599942) (iterStep (by decide : collatzStep 599942 = 299971) (iterStep (by decide : collatzStep 299971 = 449957) (iterStep (by decide : collatzStep 449957 = 674936) (iterStep (by decide : collatzStep 674936 = 337468) (iterStep (by decide : collatzStep 337468 = 168734) (iterStep (by decide : collatzStep 168734 = 84367) (iterStep (by decide : collatzStep 84367 = 126551) (iterStep (by decide : collatzStep 126551 = 189827) (iterStep (by decide : collatzStep 189827 = 284741) (iterStep (by decide : collatzStep 284741 = 427112) (iterStep (by decide : collatzStep 427112 = 213556) (iterStep (by decide : collatzStep 213556 = 106778) (iterStep (by decide : collatzStep 106778 = 53389) (iterStep (by decide : collatzStep 53389 = 80084) (iterStep (by decide : collatzStep 80084 = 40042) (rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem orbit_485366_left : collatzStep^[59] 209678410 = 674009 :=
  iterStep (by decide : collatzStep 209678410 = 104839205) (iterStep (by decide : collatzStep 104839205 = 157258808) (iterStep (by decide : collatzStep 157258808 = 78629404) (iterStep (by decide : collatzStep 78629404 = 39314702) (iterStep (by decide : collatzStep 39314702 = 19657351) (iterStep (by decide : collatzStep 19657351 = 29486027) (iterStep (by decide : collatzStep 29486027 = 44229041) (iterStep (by decide : collatzStep 44229041 = 66343562) (iterStep (by decide : collatzStep 66343562 = 33171781) (iterStep (by decide : collatzStep 33171781 = 49757672) (iterStep (by decide : collatzStep 49757672 = 24878836) (iterStep (by decide : collatzStep 24878836 = 12439418) (iterStep (by decide : collatzStep 12439418 = 6219709) (iterStep (by decide : collatzStep 6219709 = 9329564) (iterStep (by decide : collatzStep 9329564 = 4664782) (iterStep (by decide : collatzStep 4664782 = 2332391) (iterStep (by decide : collatzStep 2332391 = 3498587) (iterStep (by decide : collatzStep 3498587 = 5247881) (iterStep (by decide : collatzStep 5247881 = 7871822) (iterStep (by decide : collatzStep 7871822 = 3935911) (iterStep (by decide : collatzStep 3935911 = 5903867) (iterStep (by decide : collatzStep 5903867 = 8855801) (iterStep (by decide : collatzStep 8855801 = 13283702) (iterStep (by decide : collatzStep 13283702 = 6641851) (iterStep (by decide : collatzStep 6641851 = 9962777) (iterStep (by decide : collatzStep 9962777 = 14944166) (iterStep (by decide : collatzStep 14944166 = 7472083) (iterStep (by decide : collatzStep 7472083 = 11208125) (iterStep (by decide : collatzStep 11208125 = 16812188) (iterStep (by decide : collatzStep 16812188 = 8406094) (iterStep (by decide : collatzStep 8406094 = 4203047) (iterStep (by decide : collatzStep 4203047 = 6304571) (iterStep (by decide : collatzStep 6304571 = 9456857) (iterStep (by decide : collatzStep 9456857 = 14185286) (iterStep (by decide : collatzStep 14185286 = 7092643) (iterStep (by decide : collatzStep 7092643 = 10638965) (iterStep (by decide : collatzStep 10638965 = 15958448) (iterStep (by decide : collatzStep 15958448 = 7979224) (iterStep (by decide : collatzStep 7979224 = 3989612) (iterStep (by decide : collatzStep 3989612 = 1994806) (iterStep (by decide : collatzStep 1994806 = 997403) (iterStep (by decide : collatzStep 997403 = 1496105) (iterStep (by decide : collatzStep 1496105 = 2244158) (iterStep (by decide : collatzStep 2244158 = 1122079) (iterStep (by decide : collatzStep 1122079 = 1683119) (iterStep (by decide : collatzStep 1683119 = 2524679) (iterStep (by decide : collatzStep 2524679 = 3787019) (iterStep (by decide : collatzStep 3787019 = 5680529) (iterStep (by decide : collatzStep 5680529 = 8520794) (iterStep (by decide : collatzStep 8520794 = 4260397) (iterStep (by decide : collatzStep 4260397 = 6390596) (iterStep (by decide : collatzStep 6390596 = 3195298) (iterStep (by decide : collatzStep 3195298 = 1597649) (iterStep (by decide : collatzStep 1597649 = 2396474) (iterStep (by decide : collatzStep 2396474 = 1198237) (iterStep (by decide : collatzStep 1198237 = 1797356) (iterStep (by decide : collatzStep 1797356 = 898678) (iterStep (by decide : collatzStep 898678 = 449339) (iterStep (by decide : collatzStep 449339 = 674009) (rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem orbit_485366_right : collatzStep^[59] 1887105689 = 74890 :=
  iterStep (by decide : collatzStep 1887105689 = 2830658534) (iterStep (by decide : collatzStep 2830658534 = 1415329267) (iterStep (by decide : collatzStep 1415329267 = 2122993901) (iterStep (by decide : collatzStep 2122993901 = 3184490852) (iterStep (by decide : collatzStep 3184490852 = 1592245426) (iterStep (by decide : collatzStep 1592245426 = 796122713) (iterStep (by decide : collatzStep 796122713 = 1194184070) (iterStep (by decide : collatzStep 1194184070 = 597092035) (iterStep (by decide : collatzStep 597092035 = 895638053) (iterStep (by decide : collatzStep 895638053 = 1343457080) (iterStep (by decide : collatzStep 1343457080 = 671728540) (iterStep (by decide : collatzStep 671728540 = 335864270) (iterStep (by decide : collatzStep 335864270 = 167932135) (iterStep (by decide : collatzStep 167932135 = 251898203) (iterStep (by decide : collatzStep 251898203 = 377847305) (iterStep (by decide : collatzStep 377847305 = 566770958) (iterStep (by decide : collatzStep 566770958 = 283385479) (iterStep (by decide : collatzStep 283385479 = 425078219) (iterStep (by decide : collatzStep 425078219 = 637617329) (iterStep (by decide : collatzStep 637617329 = 956425994) (iterStep (by decide : collatzStep 956425994 = 478212997) (iterStep (by decide : collatzStep 478212997 = 717319496) (iterStep (by decide : collatzStep 717319496 = 358659748) (iterStep (by decide : collatzStep 358659748 = 179329874) (iterStep (by decide : collatzStep 179329874 = 89664937) (iterStep (by decide : collatzStep 89664937 = 134497406) (iterStep (by decide : collatzStep 134497406 = 67248703) (iterStep (by decide : collatzStep 67248703 = 100873055) (iterStep (by decide : collatzStep 100873055 = 151309583) (iterStep (by decide : collatzStep 151309583 = 226964375) (iterStep (by decide : collatzStep 226964375 = 340446563) (iterStep (by decide : collatzStep 340446563 = 510669845) (iterStep (by decide : collatzStep 510669845 = 766004768) (iterStep (by decide : collatzStep 766004768 = 383002384) (iterStep (by decide : collatzStep 383002384 = 191501192) (iterStep (by decide : collatzStep 191501192 = 95750596) (iterStep (by decide : collatzStep 95750596 = 47875298) (iterStep (by decide : collatzStep 47875298 = 23937649) (iterStep (by decide : collatzStep 23937649 = 35906474) (iterStep (by decide : collatzStep 35906474 = 17953237) (iterStep (by decide : collatzStep 17953237 = 26929856) (iterStep (by decide : collatzStep 26929856 = 13464928) (iterStep (by decide : collatzStep 13464928 = 6732464) (iterStep (by decide : collatzStep 6732464 = 3366232) (iterStep (by decide : collatzStep 3366232 = 1683116) (iterStep (by decide : collatzStep 1683116 = 841558) (iterStep (by decide : collatzStep 841558 = 420779) (iterStep (by decide : collatzStep 420779 = 631169) (iterStep (by decide : collatzStep 631169 = 946754) (iterStep (by decide : collatzStep 946754 = 473377) (iterStep (by decide : collatzStep 473377 = 710066) (iterStep (by decide : collatzStep 710066 = 355033) (iterStep (by decide : collatzStep 355033 = 532550) (iterStep (by decide : collatzStep 532550 = 266275) (iterStep (by decide : collatzStep 266275 = 399413) (iterStep (by decide : collatzStep 399413 = 599120) (iterStep (by decide : collatzStep 599120 = 299560) (iterStep (by decide : collatzStep 299560 = 149780) (iterStep (by decide : collatzStep 149780 = 74890) (rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))


theorem profile_182262 {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) :
    Profile P 546788 ↔ Profile P 278 := by
  have hL : collatzStep^[68] (10 + 144 * 546788)
      = 9 * (10 + 144 * 278) - 1 := orbit_182262_left
  have hR : collatzStep^[68] (89 + 1296 * 546788)
      = 10 + 144 * 278 := orbit_182262_right
  exact profile_iff_of_inv_selfsim hp hL hR

theorem profile_485366 {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) :
    Profile P 1456100 ↔ Profile P 520 := by
  have hL : collatzStep^[59] (10 + 144 * 1456100)
      = 9 * (10 + 144 * 520) - 1 := orbit_485366_left
  have hR : collatzStep^[59] (89 + 1296 * 1456100)
      = 10 + 144 * 520 := orbit_485366_right
  exact profile_iff_of_inv_selfsim hp hL hR

end AffineRigidity

#print axioms AffineRigidity.diff_formula
#print axioms AffineRigidity.affine_join_rigid
#print axioms AffineRigidity.defect_rigid
#print axioms AffineRigidity.profile_182262
#print axioms AffineRigidity.profile_485366
#print axioms AffineRigidity.entry_form_wall
