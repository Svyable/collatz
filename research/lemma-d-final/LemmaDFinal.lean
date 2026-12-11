import LemmaDSteps

/-! # Lemma D final assembly: density zero, no AP, no period

Core-only Lean (no Mathlib), Lean 4.35.0-rc2. Extends `LemmaDSteps`
(per-block integer bound
`3^(3J/5) * 2^(J - 3J/5) * blockCount ≤ 5^J`) to the final assembly:

* `rayCount_density`: for every affine ray `A + P*u` (`P > 0`) and
  every `R`, eventually `R * #{u < 32^r : survives (A + P*u)} < 32^r`.
  Density zero along the ray, in integer form (no reals, no `O(·)`).
* `finite_ray_union_no_ap`: a finite union of ray label sets
  `{b i + d i * t : survives (n i + s i * t)}` (`i < R`, `s i, d i > 0`)
  contains no infinite arithmetic progression `c + M*k`, `M > 0`.
* `finite_ray_union_not_periodic`: hence such a union, if nonempty,
  is not `M`-periodic for any `M > 0`.

This is the assembly that `OVERNIGHT6.md` (written proof) and
`LemmaDSteps` (per-block bound) left as residual: dyadic block sum
over `J ≤ 5r + (A + P)`, finite union over rays by counting
(pigeonhole in counting form, no equidistribution).

Exact labels / caveats that travel: the ray family here is abstract
(`i < R`); identifying it with the vendored 18,822-ray table in
`PaidMach.lean` (and upstream `sparse`) is the landing-time check,
exactly as in the earlier packets. No claim about Collatz itself.
-/

namespace LemmaD

/-! ### Growth lemmas (integer Bernoulli / doubling blocks) -/

/-- If `2A ≤ B` then `(d+1) * A^d ≤ B^d`: exponential beats linear. -/
theorem succ_mul_pow_le_of_double {A B : Nat} (h : 2 * A ≤ B) :
    ∀ d, (d + 1) * A ^ d ≤ B ^ d := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : (d + 2) * A ≤ (d + 1) * B := by
      have h2 : (d + 1) * (2 * A) ≤ (d + 1) * B :=
        Nat.mul_le_mul_left _ h
      have h3 : (d + 1) * (2 * A) = (2 * d + 2) * A := by
        simp only [Nat.add_mul, Nat.one_mul]
        ac_rfl
      rw [h3] at h2
      have h4 : (d + 2) * A ≤ (2 * d + 2) * A :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have h5 : (d + 2) * A ^ (d + 1) ≤ (d + 1) * B * A ^ d := by
      rw [Nat.pow_succ']
      have e1 : (d + 2) * (A * A ^ d) = ((d + 2) * A) * A ^ d := by
        ac_rfl
      have e2 : (d + 1) * B * A ^ d = ((d + 1) * B) * A ^ d := by
        ac_rfl
      rw [e1, e2]
      exact Nat.mul_le_mul_right _ h1
    have hgoal : (d + 1 + 1) * A ^ (d + 1) = (d + 2) * A ^ (d + 1) := by
      congr 1
    rw [hgoal]
    have h6 : (d + 1) * B * A ^ d ≤ B ^ (d + 1) := by
      rw [Nat.pow_succ']
      have e1 : (d + 1) * B * A ^ d = B * ((d + 1) * A ^ d) := by
        ac_rfl
      rw [e1]
      exact Nat.mul_le_mul_left _ ih
    omega

/-- If `2A ≤ B`, then `C * (D+1) * A^D < B^D` for all large `D`. -/
theorem growth_poly_all {A B : Nat} (h : 2 * A ≤ B) (hA : 0 < A)
    (C : Nat) :
    ∃ D0, ∀ D, D0 ≤ D → C * (D + 1) * A ^ D < B ^ D := by
  -- First one large `D₁ = 3d` with the bound, then step preservation.
  obtain ⟨d, hd⟩ : ∃ d, C + 4 ≤ d ∧
      C * (3 * d + 1) * A ^ (3 * d) < B ^ (3 * d) := by
    refine ⟨C + 4, Nat.le_refl _, ?_⟩
    -- work with a general `d ≥ C + 4`, applied at `d = C + 4`
    have key : ∀ d, C + 4 ≤ d →
        C * (3 * d + 1) * A ^ (3 * d) < B ^ (3 * d) := by
      intro d hdC
      have h1 : (d + 1) * A ^ d ≤ B ^ d := succ_mul_pow_le_of_double h d
      have h2 : 2 ^ d * A ^ d ≤ B ^ d := by
        have e : 2 ^ d * A ^ d = (2 * A) ^ d := by
          rw [Nat.mul_pow]
        rw [e]
        exact Nat.pow_le_pow_left h d
      -- Multiply the three bounds: (d+1)·2^d·2^d · A^(3d) ≤ B^(3d).
      have hprod : ((d + 1) * 2 ^ d * 2 ^ d) * A ^ (3 * d)
          ≤ B ^ (3 * d) := by
        have step1 : ((d + 1) * A ^ d) * (2 ^ d * A ^ d)
            ≤ B ^ d * B ^ d := Nat.mul_le_mul h1 h2
        have step2 : (((d + 1) * A ^ d) * (2 ^ d * A ^ d))
              * (2 ^ d * A ^ d)
            ≤ (B ^ d * B ^ d) * B ^ d := Nat.mul_le_mul step1 h2
        have eL : (((d + 1) * A ^ d) * (2 ^ d * A ^ d))
              * (2 ^ d * A ^ d)
            = ((d + 1) * 2 ^ d * 2 ^ d) * A ^ (3 * d) := by
          have eA : A ^ d * A ^ d * A ^ d = A ^ (3 * d) := by
            rw [← Nat.pow_add, ← Nat.pow_add]
            congr 1
            omega
          -- rearrange, then fold the A-powers
          have e1 : (((d + 1) * A ^ d) * (2 ^ d * A ^ d))
                * (2 ^ d * A ^ d)
              = ((d + 1) * 2 ^ d * 2 ^ d) * (A ^ d * A ^ d * A ^ d) := by
            ac_rfl
          rw [e1, eA]
        have eR : (B ^ d * B ^ d) * B ^ d = B ^ (3 * d) := by
          rw [← Nat.pow_add, ← Nat.pow_add]
          congr 1
          omega
        rw [eL, eR] at step2
        exact step2
      -- Coefficient: C·(3d+1) < (d+1)·2^d·2^d for d = C+4.
      have hcoef : C * (3 * d + 1) < (d + 1) * 2 ^ d * 2 ^ d := by
        have h2d : d + 1 ≤ 2 ^ d := by
          have := Nat.lt_two_pow_self (n := d)
          omega
        have h4d : (d + 1) * (d + 1) ≤ 2 ^ d * 2 ^ d :=
          Nat.mul_le_mul h2d h2d
        have hL : C * (3 * d + 1) ≤ d * (4 * d) := by
          apply Nat.mul_le_mul (by omega) (by omega)
        have hR : 5 * (d * d) ≤ (d + 1) * ((d + 1) * (d + 1)) := by
          have e1 : (d + 1) * ((d + 1) * (d + 1))
              = (d + 1) * (d * d) + (2 * d + 1) * (d + 1) := by
            simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
            have hdd2 : d * (d * 2) = 2 * (d * d) := by ac_rfl
            have hdd3 : (2 * d) * d = 2 * (d * d) := by ac_rfl
            omega
          have hdd : d * d ≤ (d + 1) * (d * d) :=
            Nat.le_mul_of_pos_left _ (by omega)
          have h5 : 5 * (d * d) ≤ (d + 1) * (d * d) := by
            have e2 : (d + 1) * (d * d) = d * (d * d) + d * d := by
              simp only [Nat.add_mul, Nat.one_mul]
            have hge : 4 * (d * d) ≤ d * (d * d) := by
              have e3 : d * (d * d) = d * d * d := by ac_rfl
              have e4 : 4 * (d * d) = (d * d) * 4 := by ac_rfl
              rw [e3, e4]
              exact Nat.mul_le_mul_left _ (by omega)
            omega
          omega
        have eR2 : (d + 1) * 2 ^ d * 2 ^ d
            = (d + 1) * (2 ^ d * 2 ^ d) := by ac_rfl
        have hmid : (d + 1) * ((d + 1) * (d + 1))
            ≤ (d + 1) * (2 ^ d * 2 ^ d) :=
          Nat.mul_le_mul_left _ h4d
        have hLd : d * (4 * d) = 4 * (d * d) := by ac_rfl
        have hq : 0 < d * d := Nat.mul_pos (by omega) (by omega)
        omega
      have hpos : 0 < A ^ (3 * d) := Nat.pow_pos hA
      have hlt : C * (3 * d + 1) * A ^ (3 * d)
          < ((d + 1) * 2 ^ d * 2 ^ d) * A ^ (3 * d) := by
        have e1 : C * (3 * d + 1) * A ^ (3 * d)
            = (C * (3 * d + 1)) * A ^ (3 * d) := by ac_rfl
        rw [e1]
        exact (Nat.mul_lt_mul_right hpos).mpr hcoef
      omega
    exact key (C + 4) (Nat.le_refl _)
  refine ⟨3 * d, fun D hD => ?_⟩
  -- Step preservation from D₁ = 3d upward, by offset induction.
  obtain ⟨e, rfl⟩ : ∃ e, D = 3 * d + e := ⟨D - 3 * d, by omega⟩
  induction e with
  | zero =>
    have e1 : 3 * d + 0 = 3 * d := by omega
    rw [e1]
    exact hd.2
  | succ e ih =>
    have hstep : C * (3 * d + e + 1 + 1) * A ^ (3 * d + e + 1)
        ≤ B * (C * (3 * d + e + 1) * A ^ (3 * d + e)) := by
      rw [Nat.pow_succ']
      have hcoef : (3 * d + e + 1 + 1) * A ≤ (3 * d + e + 1) * B := by
        have h2 : (3 * d + e + 1) * (2 * A)
            ≤ (3 * d + e + 1) * B := Nat.mul_le_mul_left _ h
        have h3 : (3 * d + e + 1) * (2 * A)
            = (2 * (3 * d + e + 1)) * A := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
          ac_rfl
        rw [h3] at h2
        have h4 : (3 * d + e + 1 + 1) * A
            ≤ (2 * (3 * d + e + 1)) * A :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have eL : C * (3 * d + e + 1 + 1) * (A * A ^ (3 * d + e))
          = (C * ((3 * d + e + 1 + 1) * A)) * A ^ (3 * d + e) := by
        ac_rfl
      have eR : B * (C * (3 * d + e + 1) * A ^ (3 * d + e))
          = (C * ((3 * d + e + 1) * B)) * A ^ (3 * d + e) := by
        ac_rfl
      rw [eL, eR]
      apply Nat.mul_le_mul_right
      exact Nat.mul_le_mul_left _ hcoef
    have hB : B * (C * (3 * d + e + 1) * A ^ (3 * d + e))
        < B * B ^ (3 * d + e) :=
      (Nat.mul_lt_mul_left (by omega : 0 < B)).mpr (ih (by omega))
    have e1 : 3 * d + (e + 1) = 3 * d + e + 1 := by omega
    have eB : B ^ (3 * d + e + 1) = B * B ^ (3 * d + e) :=
      Nat.pow_succ'
    rw [e1, eB]
    omega

/-! ### Block count bound in closed form -/

/-- Surviving ray parameters in dyadic block `J` (source in
`[2^(J-1), 2^J)`), as a Bool predicate on the parameter `u`. -/
def blockPred (A P J u : Nat) : Bool :=
  survives (A + P * u) && decide (A + P * u < 2 ^ J)
    && decide (2 ^ J ≤ 2 * (A + P * u))

/-- Number of surviving ray parameters `u < T` in dyadic block `J`. -/
def blockCount (A P J T : Nat) : Nat :=
  sumBelow (fun u => if blockPred A P J u = true then 1 else 0) T

/-- Number of surviving ray parameters `u < 32^r` on ray `A + P*u`. -/
def rayCount (A P r : Nat) : Nat :=
  sumBelow (fun u => if survives (A + P * u) = true then 1 else 0)
    (32 ^ r)

theorem term_le_sumBelow {f : Nat → Nat} {i n : Nat} (hi : i < n) :
    f i ≤ sumBelow f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    show f i ≤ sumBelow f n + f n
    by_cases h : i < n
    · have := ih h
      omega
    · have hi_eq : i = n := by omega
      subst hi_eq
      omega

theorem sumBelow_const (c n : Nat) :
    sumBelow (fun _ => c) n = n * c := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    show sumBelow (fun _ => c) n + c = (n + 1) * c
    rw [ih]
    simp only [Nat.add_mul, Nat.one_mul]

/-- Per-block bound, closed form: `blockCount ≤ 625 * 29^(J/5)`.
From `block_weighted_bound`: the weight `3^(3J/5)2^(J-3J/5)` is at
least `108^(J/5)`, and `5^J ≤ 625 * 3125^(J/5) ≤ 625 * 29^(J/5) *
108^(J/5)` since `3125 ≤ 29 * 108 = 3132`. -/
theorem blockCount_le (A P J T : Nat) (hP : 0 < P) :
    blockCount A P J T ≤ 625 * 29 ^ (J / 5) := by
  have hw := block_weighted_bound A P J T hP
  unfold blockCount blockPred
  -- weight lower bound
  have hW : 108 ^ (J / 5) ≤ 3 ^ (3 * J / 5) * 2 ^ (J - 3 * J / 5) := by
    have e108 : (108 : Nat) ^ (J / 5)
        = 3 ^ (3 * (J / 5)) * 2 ^ (2 * (J / 5)) := by
      have e1 : (108 : Nat) = 3 ^ 3 * 2 ^ 2 := by decide
      rw [e1, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    rw [e108]
    apply Nat.mul_le_mul
    · exact Nat.pow_le_pow_right (by decide) (by omega)
    · exact Nat.pow_le_pow_right (by decide) (by omega)
  -- 5^J upper bound
  have h5 : (5 : Nat) ^ J ≤ 625 * (29 ^ (J / 5) * 108 ^ (J / 5)) := by
    have hJ : J ≤ 5 * (J / 5) + 4 := by omega
    have step1 : (5 : Nat) ^ J ≤ 5 ^ (5 * (J / 5) + 4) :=
      Nat.pow_le_pow_right (by decide) hJ
    have e1 : (5 : Nat) ^ (5 * (J / 5) + 4)
        = 625 * 3125 ^ (J / 5) := by
      rw [Nat.pow_add, Nat.pow_mul,
        show (5 : Nat) ^ 5 = 3125 from by decide,
        show (5 : Nat) ^ 4 = 625 from by decide, Nat.mul_comm]
    have step2 : (3125 : Nat) ^ (J / 5)
        ≤ 29 ^ (J / 5) * 108 ^ (J / 5) := by
      have e2 : (29 : Nat) ^ (J / 5) * 108 ^ (J / 5)
          = 3132 ^ (J / 5) := by
        rw [← Nat.mul_pow]
      rw [e2]
      exact Nat.pow_le_pow_left (by decide) _
    have step3 : 625 * 3125 ^ (J / 5)
        ≤ 625 * (29 ^ (J / 5) * 108 ^ (J / 5)) :=
      Nat.mul_le_mul_left _ step2
    omega
  -- combine and cancel 108^(J/5)
  have hpos : 0 < 108 ^ (J / 5) := Nat.pow_pos (by decide)
  have hchain : 108 ^ (J / 5)
        * sumBelow (fun u => if (survives (A + P * u)
            && decide (A + P * u < 2 ^ J)
            && decide (2 ^ J ≤ 2 * (A + P * u))) = true
            then 1 else 0) T
      ≤ (625 * 29 ^ (J / 5)) * 108 ^ (J / 5) := by
    have step1 : 108 ^ (J / 5)
          * sumBelow (fun u => if (survives (A + P * u)
              && decide (A + P * u < 2 ^ J)
              && decide (2 ^ J ≤ 2 * (A + P * u))) = true
              then 1 else 0) T
        ≤ (3 ^ (3 * J / 5) * 2 ^ (J - 3 * J / 5))
          * sumBelow (fun u => if (survives (A + P * u)
              && decide (A + P * u < 2 ^ J)
              && decide (2 ^ J ≤ 2 * (A + P * u))) = true
              then 1 else 0) T :=
      Nat.mul_le_mul_right _ hW
    have e1 : (625 * 29 ^ (J / 5)) * 108 ^ (J / 5)
        = 625 * (29 ^ (J / 5) * 108 ^ (J / 5)) := by ac_rfl
    omega
  have ecomm : sumBelow (fun u => if (survives (A + P * u)
        && decide (A + P * u < 2 ^ J)
        && decide (2 ^ J ≤ 2 * (A + P * u))) = true
        then 1 else 0) T * 108 ^ (J / 5)
      ≤ (625 * 29 ^ (J / 5)) * 108 ^ (J / 5) := by
    rw [Nat.mul_comm] at hchain
    exact hchain
  exact Nat.le_of_mul_le_mul_right ecomm hpos

/-! ### Dyadic block sum: ray density bound -/

theorem sumBelow_indicator_zero_le (n : Nat) :
    sumBelow (fun u => if u = 0 then 1 else 0) n ≤ 1 := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    show sumBelow (fun u => if u = 0 then 1 else 0) n
        + (if n = 0 then 1 else 0) ≤ 1
    by_cases hn : n = 0
    · subst hn
      simp [sumBelow]
    · rw [ite_eq_right hn, Nat.add_zero]
      exact ih

/-- Block sum bound: `rayCount A P r ≤ 1 + (5r + (A+P) + 1) *
625 * 29^(r + (A+P))`. Each surviving parameter with positive source
lies in exactly one dyadic block `J ≤ 5r + (A+P)`; sum the per-block
bounds. The `+1` is the possible zero source. -/
theorem rayCount_le (A P r : Nat) (hP : 0 < P) :
    rayCount A P r
      ≤ 1 + (5 * r + (A + P) + 1) * (625 * 29 ^ (r + (A + P))) := by
  -- pointwise: indicator ≤ [u = 0] + sum over blocks
  have hpoint : ∀ u, u < 32 ^ r →
      (if survives (A + P * u) = true then 1 else 0)
        ≤ (if u = 0 then 1 else 0)
          + sumBelow (fun J => if blockPred A P J u = true
              then 1 else 0) (5 * r + (A + P) + 1) := by
    intro u hu
    by_cases hs : survives (A + P * u) = true
    · rw [ite_eq_left hs]
      by_cases hx : A + P * u = 0
      · have hu0 : u = 0 := by
          by_cases h0 : u = 0
          · exact h0
          · have : 0 < P * u := Nat.mul_pos hP (by omega)
            omega
        rw [ite_eq_left hu0]
        omega
      · have hxpos : 0 < A + P * u := by omega
        -- the block J₀ = log2 x + 1 contributes 1
        have hxlt : A + P * u < 2 ^ (5 * r + (A + P)) := by
          have h1 : A + P * u < A + P * 32 ^ r := by
            have hlt : P * u < P * 32 ^ r :=
              (Nat.mul_lt_mul_left hP).mpr hu
            omega
          have h2 : A + P * 32 ^ r ≤ (A + P) * 32 ^ r := by
            have e1 : (A + P) * 32 ^ r = A * 32 ^ r + P * 32 ^ r := by
              simp only [Nat.add_mul]
            have hA : A ≤ A * 32 ^ r := by
              have h32 : 1 ≤ 32 ^ r := Nat.one_le_pow r 32 (by decide)
              calc A = A * 1 := by rw [Nat.mul_one]
                _ ≤ A * 32 ^ r := Nat.mul_le_mul_left _ h32
            omega
          have h3 : (A + P) * 32 ^ r < 2 ^ (A + P) * 32 ^ r := by
            have hlt : A + P < 2 ^ (A + P) := Nat.lt_two_pow_self
            have hpos : 0 < 32 ^ r := Nat.pow_pos (by decide)
            exact (Nat.mul_lt_mul_right hpos).mpr hlt
          have e2 : 2 ^ (A + P) * 32 ^ r = 2 ^ (5 * r + (A + P)) := by
            have e32 : (32 : Nat) ^ r = 2 ^ (5 * r) := by
              rw [show (32 : Nat) = 2 ^ 5 from by decide,
                ← Nat.pow_mul]
            rw [e32, ← Nat.pow_add]
            congr 1
            omega
          omega
        have hJ0 : Nat.log2 (A + P * u) + 1 < 5 * r + (A + P) + 1 := by
          have hlog : Nat.log2 (A + P * u) < 5 * r + (A + P) :=
            (Nat.log2_lt hx).mpr hxlt
          omega
        have hterm : (if blockPred A P (Nat.log2 (A + P * u) + 1) u
              = true then 1 else 0) = 1 := by
          have hlt2 : A + P * u < 2 ^ (Nat.log2 (A + P * u) + 1) :=
            lt_pow_log2_succ hxpos
          have hge2 : 2 ^ (Nat.log2 (A + P * u) + 1)
              ≤ 2 * (A + P * u) := by
            rw [Nat.pow_succ']
            have := pow_log2_le hxpos
            omega
          unfold blockPred
          simp [hs, hlt2, hge2]
        have hle := term_le_sumBelow (f := fun J =>
          if blockPred A P J u = true then 1 else 0) hJ0
        rw [hterm] at hle
        omega
    · rw [ite_eq_right hs]
      omega
  -- sum over u, swap sums, bound each block
  unfold rayCount
  have hsum1 : sumBelow (fun u => if survives (A + P * u) = true
        then 1 else 0) (32 ^ r)
      ≤ sumBelow (fun u => (if u = 0 then 1 else 0)
          + sumBelow (fun J => if blockPred A P J u = true
              then 1 else 0) (5 * r + (A + P) + 1)) (32 ^ r) :=
    sumBelow_mono hpoint
  rw [sumBelow_add_fun] at hsum1
  have hzero : sumBelow (fun u => if u = 0 then 1 else 0) (32 ^ r)
      ≤ 1 := sumBelow_indicator_zero_le _
  have hswap : sumBelow (fun u => sumBelow (fun J =>
        if blockPred A P J u = true then 1 else 0)
        (5 * r + (A + P) + 1)) (32 ^ r)
      = sumBelow (fun J => blockCount A P J (32 ^ r))
        (5 * r + (A + P) + 1) := by
    unfold blockCount
    exact sumBelow_swap _ _ _
  have hblocks : sumBelow (fun J => blockCount A P J (32 ^ r))
        (5 * r + (A + P) + 1)
      ≤ (5 * r + (A + P) + 1) * (625 * 29 ^ (r + (A + P))) := by
    have hmono : sumBelow (fun J => blockCount A P J (32 ^ r))
          (5 * r + (A + P) + 1)
        ≤ sumBelow (fun _ => 625 * 29 ^ (r + (A + P)))
          (5 * r + (A + P) + 1) := by
      apply sumBelow_mono
      intro J hJ
      have h1 := blockCount_le A P J (32 ^ r) hP
      have h2 : 625 * 29 ^ (J / 5) ≤ 625 * 29 ^ (r + (A + P)) := by
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_right (by decide)
        omega
      omega
    rw [sumBelow_const] at hmono
    exact hmono
  omega

/-- Density zero along a ray, integer form: for every `R`, eventually
`R * rayCount A P r < 32^r`. -/
theorem rayCount_density (A P : Nat) (hP : 0 < P) (R : Nat) :
    ∃ r0, ∀ r, r0 ≤ r → R * rayCount A P r < 32 ^ r := by
  -- Polynomial-times-exponential bound for rayCount.
  have hbound : ∀ r, rayCount A P r
      ≤ (1 + (625 * 29 ^ (A + P)) * (A + P + 6)) * (r + 1) * 29 ^ r := by
    intro r
    have h1 := rayCount_le A P r hP
    have e29 : (625 : Nat) * 29 ^ (r + (A + P))
        = (625 * 29 ^ (A + P)) * 29 ^ r := by
      rw [Nat.pow_add]
      ac_rfl
    rw [e29] at h1
    have hcoef : 5 * r + (A + P) + 1 ≤ (A + P + 6) * (r + 1) := by
      have e1 : (A + P + 6) * (r + 1)
          = (A + P + 6) * r + (A + P + 6) := by
        simp only [Nat.mul_add, Nat.mul_one]
      have h2 : 5 * r ≤ (A + P + 6) * r :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hterm : (5 * r + (A + P) + 1)
          * ((625 * 29 ^ (A + P)) * 29 ^ r)
        ≤ ((625 * 29 ^ (A + P)) * (A + P + 6)) * (r + 1) * 29 ^ r := by
      have step1 : (5 * r + (A + P) + 1)
            * ((625 * 29 ^ (A + P)) * 29 ^ r)
          ≤ ((A + P + 6) * (r + 1))
            * ((625 * 29 ^ (A + P)) * 29 ^ r) :=
        Nat.mul_le_mul_right _ hcoef
      have e1 : ((A + P + 6) * (r + 1))
            * ((625 * 29 ^ (A + P)) * 29 ^ r)
          = ((625 * 29 ^ (A + P)) * (A + P + 6)) * (r + 1) * 29 ^ r := by
        ac_rfl
      omega
    have hone : 1 ≤ 1 * (r + 1) * 29 ^ r := by
      have h29 : 1 ≤ 29 ^ r := Nat.one_le_pow r 29 (by decide)
      have e1 : 1 * (r + 1) * 29 ^ r = (r + 1) * 29 ^ r := by
        rw [Nat.one_mul]
      rw [e1]
      calc 1 = 1 * 1 := by rw [Nat.mul_one]
        _ ≤ (r + 1) * 29 ^ r :=
          Nat.mul_le_mul (by omega) h29
    have e2 : (1 + (625 * 29 ^ (A + P)) * (A + P + 6)) * (r + 1)
          * 29 ^ r
        = 1 * (r + 1) * 29 ^ r
          + ((625 * 29 ^ (A + P)) * (A + P + 6)) * (r + 1) * 29 ^ r := by
      simp only [Nat.add_mul]
    omega
  -- Growth: R·C₁·(r+1)·29^r < 32^r for large r, via blocks of 8
  -- (2·29^8 ≤ 32^8 by decide).
  obtain ⟨D0, hD0⟩ := growth_poly_all (A := 29 ^ 8) (B := 32 ^ 8)
    (by decide) (by decide)
    (R * (1 + (625 * 29 ^ (A + P)) * (A + P + 6)) * 9 * 29 ^ 7)
  refine ⟨8 * D0, fun r hr => ?_⟩
  have hD : D0 ≤ r / 8 := by omega
  have hgrow := hD0 (r / 8) hD
  have hr_eq : r = 8 * (r / 8) + r % 8 := by omega
  have he : r % 8 ≤ 7 := by omega
  -- Bound R * rayCount by the growth left side.
  have hLHS : R * rayCount A P r
      ≤ (R * (1 + (625 * 29 ^ (A + P)) * (A + P + 6)) * 9 * 29 ^ 7)
        * (r / 8 + 1) * (29 ^ 8) ^ (r / 8) := by
    have step1 : R * rayCount A P r
        ≤ R * ((1 + (625 * 29 ^ (A + P)) * (A + P + 6))
            * (r + 1) * 29 ^ r) :=
      Nat.mul_le_mul_left _ (hbound r)
    have h29r : (29 : Nat) ^ r ≤ 29 ^ 7 * (29 ^ 8) ^ (r / 8) := by
      have e0 : (29 : Nat) ^ r = 29 ^ (8 * (r / 8) + r % 8) := by
        congr 1
      rw [e0, Nat.pow_add, Nat.pow_mul]
      have hle : (29 : Nat) ^ (r % 8) ≤ 29 ^ 7 :=
        Nat.pow_le_pow_right (by decide) he
      have e2 : (29 : Nat) ^ 7 * (29 ^ 8) ^ (r / 8)
          = (29 ^ 8) ^ (r / 8) * 29 ^ 7 := by ac_rfl
      rw [e2]
      exact Nat.mul_le_mul_left _ hle
    have hr1 : r + 1 ≤ 9 * (r / 8 + 1) := by omega
    have step2 : R * ((1 + (625 * 29 ^ (A + P)) * (A + P + 6))
          * (r + 1) * 29 ^ r)
        ≤ (R * (1 + (625 * 29 ^ (A + P)) * (A + P + 6)) * 9 * 29 ^ 7)
          * (r / 8 + 1) * (29 ^ 8) ^ (r / 8) := by
      have m1 : (1 + (625 * 29 ^ (A + P)) * (A + P + 6))
            * (r + 1) * 29 ^ r
          ≤ (1 + (625 * 29 ^ (A + P)) * (A + P + 6))
            * (9 * (r / 8 + 1)) * (29 ^ 7 * (29 ^ 8) ^ (r / 8)) := by
        apply Nat.mul_le_mul _ h29r
        apply Nat.mul_le_mul_left
        exact hr1
      have m2 := Nat.mul_le_mul_left R m1
      have e1 : R * ((1 + (625 * 29 ^ (A + P)) * (A + P + 6))
            * (9 * (r / 8 + 1)) * (29 ^ 7 * (29 ^ 8) ^ (r / 8)))
          = (R * (1 + (625 * 29 ^ (A + P)) * (A + P + 6)) * 9 * 29 ^ 7)
            * (r / 8 + 1) * (29 ^ 8) ^ (r / 8) := by ac_rfl
      omega
    omega
  have hRHS : ((32 : Nat) ^ 8) ^ (r / 8) ≤ 32 ^ r := by
    have e1 : ((32 : Nat) ^ 8) ^ (r / 8) = 32 ^ (8 * (r / 8)) := by
      rw [← Nat.pow_mul]
    rw [e1]
    apply Nat.pow_le_pow_right (by decide)
    omega
  omega

/-- Uniform density over a finite family of rays `i < R`. -/
theorem rayCount_density_uniform (A P : Nat → Nat) (R R' : Nat)
    (hP : ∀ i, i < R → 0 < P i) :
    ∃ r0, ∀ i, i < R → ∀ r, r0 ≤ r →
      R' * rayCount (A i) (P i) r < 32 ^ r := by
  induction R with
  | zero =>
    exact ⟨0, fun i hi => by omega⟩
  | succ R ih =>
    obtain ⟨r1, hr1⟩ := ih (fun i hi => hP i (by omega))
    obtain ⟨r2, hr2⟩ := rayCount_density (A R) (P R)
      (hP R (by omega)) R'
    refine ⟨Nat.max r1 r2, fun i hi r hr => ?_⟩
    have hmax1 : r1 ≤ Nat.max r1 r2 := Nat.le_max_left r1 r2
    have hmax2 : r2 ≤ Nat.max r1 r2 := Nat.le_max_right r1 r2
    by_cases hiR : i < R
    · exact hr1 i hiR r (by omega)
    · have hi_eq : i = R := by omega
      subst hi_eq
      exact hr2 r (by omega)

/-! ### Finite union of rays: no AP, no period -/

/-- Label set of a finite family of rays: `c` is hit by ray `i < R`
at parameter `t` with surviving source. This is the abstract form of
the vendored sparse set `S` (18,822 rays); identifying the family
with that table is the landing-time check. -/
def RayUnion (R : Nat) (n s b d : Nat → Nat) (c : Nat) : Prop :=
  ∃ i, i < R ∧ ∃ t, c = b i + d i * t ∧ survives (n i + s i * t) = true

theorem sumBelow_indicator_eq_one {a R : Nat} (ha : a < R) :
    sumBelow (fun i => if a = i then 1 else 0) R = 1 := by
  induction R with
  | zero => omega
  | succ R ih =>
    show sumBelow (fun i => if a = i then 1 else 0) R
        + (if a = R then 1 else 0) = 1
    by_cases h : a < R
    · rw [ite_eq_right (by omega : ¬ a = R), Nat.add_zero]
      exact ih h
    · have haR : a = R := by omega
      rw [ite_eq_left haR]
      have hz : sumBelow (fun i => if a = i then 1 else 0) R = 0 := by
        apply sumBelow_eq_zero
        intro i hi
        rw [ite_eq_right (by omega : ¬ a = i)]
      omega

theorem sumBelow_lt_of_forall_lt {f : Nat → Nat} {N R : Nat}
    (hR : 0 < R) (h : ∀ i, i < R → f i < N) :
    sumBelow f R < R * N := by
  induction R with
  | zero => omega
  | succ R ih =>
    show sumBelow f R + f R < (R + 1) * N
    have e1 : (R + 1) * N = R * N + N := by
      simp only [Nat.add_mul, Nat.one_mul]
    by_cases hR0 : R = 0
    · subst hR0
      simp only [sumBelow, Nat.zero_add]
      have := h 0 (by omega)
      omega
    · have hih := ih (by omega) (fun i hi => h i (by omega))
      have hf := h R (by omega)
      omega

/-- **No infinite AP in a finite ray union.** If `c + M*k` (`M > 0`)
were hit by rays `i < R` for every `k`, counting the first `32^r`
terms by ray and bounding each ray's hits by its surviving-parameter
count contradicts ray density zero. -/
theorem finite_ray_union_no_ap {R c M : Nat} (hM : 0 < M)
    (n s b d : Nat → Nat)
    (hs : ∀ i, i < R → 0 < s i) (hd : ∀ i, i < R → 0 < d i) :
    ¬ ∀ k, RayUnion R n s b d (c + M * k) := by
  intro h
  -- Choose a ray and parameter for each k.
  let iOf : Nat → Nat := fun k => Classical.choose (h k)
  have hiOf : ∀ k, iOf k < R :=
    fun k => (Classical.choose_spec (h k)).1
  let tOf : Nat → Nat :=
    fun k => Classical.choose (Classical.choose_spec (h k)).2
  have htOf : ∀ k, c + M * k = b (iOf k) + d (iOf k) * tOf k
      ∧ survives (n (iOf k) + s (iOf k) * tOf k) = true :=
    fun k => Classical.choose_spec (Classical.choose_spec (h k)).2
  have hR : 0 < R := by
    have := hiOf 0
    omega
  -- Scale: labels c + M*k for k < 32^r have parameters < 32^(r+K0).
  obtain ⟨r0, hr0⟩ := rayCount_density_uniform n s R
    (R * 32 ^ (c + M + 1 + 1)) hs
  -- Hits per ray among k < 32^r0.
  have hHits_le : ∀ i, i < R →
      sumBelow (fun k => if iOf k = i then 1 else 0) (32 ^ r0)
        ≤ rayCount (n i) (s i) (r0 + (c + M + 1)) := by
    intro i hi
    have hcount := count_le_of_inj
      (Q := fun k => decide (iOf k = i))
      (P := fun u => survives (n i + s i * u))
      (f := tOf) (n := 32 ^ r0) (N := 32 ^ (r0 + (c + M + 1)))
      (by
        intro k1 k2 _ _ h1 h2 hEq
        simp only [decide_eq_true_eq] at h1 h2
        have e1 := (htOf k1).1
        have e2 := (htOf k2).1
        rw [h1, hEq] at e1
        rw [h2] at e2
        have hMk : M * k1 = M * k2 := by omega
        exact Nat.eq_of_mul_eq_mul_left hM hMk)
      (by
        intro k hk _
        have e1 := (htOf k).1
        have hdi : 0 < d (iOf k) := hd _ (hiOf k)
        have ht_le : tOf k ≤ c + M * k := by
          have hle1 : tOf k ≤ d (iOf k) * tOf k := by
            calc tOf k = 1 * tOf k := by rw [Nat.one_mul]
              _ ≤ d (iOf k) * tOf k :=
                Nat.mul_le_mul_right _ hdi
          omega
        have hlt1 : c + M * k < c + M * 32 ^ r0 + 1 := by
          have hlt : M * k < M * 32 ^ r0 :=
            (Nat.mul_lt_mul_left hM).mpr hk
          omega
        have hle2 : c + M * 32 ^ r0 + 1
            ≤ (c + M + 1) * 32 ^ r0 := by
          have e2 : (c + M + 1) * 32 ^ r0
              = c * 32 ^ r0 + M * 32 ^ r0 + 32 ^ r0 := by
            simp only [Nat.add_mul, Nat.one_mul]
          have hc : c ≤ c * 32 ^ r0 := by
            have h32 : 1 ≤ 32 ^ r0 := Nat.one_le_pow r0 32 (by decide)
            calc c = c * 1 := by rw [Nat.mul_one]
              _ ≤ c * 32 ^ r0 := Nat.mul_le_mul_left _ h32
          have h32 : 1 ≤ 32 ^ r0 := Nat.one_le_pow r0 32 (by decide)
          omega
        have hle3 : (c + M + 1) * 32 ^ r0
            ≤ 32 ^ (c + M + 1) * 32 ^ r0 := by
          apply Nat.mul_le_mul_right
          calc c + M + 1 ≤ 2 ^ (c + M + 1) := Nat.le_of_lt Nat.lt_two_pow_self
            _ ≤ 32 ^ (c + M + 1) :=
              Nat.pow_le_pow_left (by decide) _
        have e3 : 32 ^ (c + M + 1) * 32 ^ r0
            = 32 ^ (r0 + (c + M + 1)) := by
          rw [← Nat.pow_add]
          congr 1
          omega
        omega)
      (by
        intro k _ hkQ
        simp only [decide_eq_true_eq] at hkQ
        have e2 := (htOf k).2
        rw [hkQ] at e2
        exact e2)
    -- Convert indicator forms.
    have eL : sumBelow (fun k => if iOf k = i then 1 else 0) (32 ^ r0)
        = sumBelow (fun k => if decide (iOf k = i) = true
            then 1 else 0) (32 ^ r0) := by
      apply sumBelow_congr
      intro k _
      by_cases hk : iOf k = i
      · rw [ite_eq_left hk, ite_eq_left (by simp [hk])]
      · rw [ite_eq_right hk, ite_eq_right (by simp [hk])]
    unfold rayCount
    omega
  -- Density: R * hits_i < 32^r0 for each i.
  have hHits_lt : ∀ i, i < R →
      R * sumBelow (fun k => if iOf k = i then 1 else 0) (32 ^ r0)
        < 32 ^ r0 := by
    intro i hi
    have hdense := hr0 i hi (r0 + (c + M + 1)) (by omega)
    -- (R * 32^(K0+1)) * rayCount < 32^(r0+K0), K0 = c+M+1;
    -- cancel 32^K0 to get 32 * (R * rayCount) < 32^r0.
    have hcancel : 32 * (R * rayCount (n i) (s i) (r0 + (c + M + 1)))
        < 32 ^ r0 := by
      have eL : (R * 32 ^ (c + M + 1 + 1))
            * rayCount (n i) (s i) (r0 + (c + M + 1))
          = (32 * (R * rayCount (n i) (s i) (r0 + (c + M + 1))))
            * 32 ^ (c + M + 1) := by
        rw [Nat.pow_succ']
        ac_rfl
      have eR : (32 : Nat) ^ (r0 + (c + M + 1))
          = 32 ^ r0 * 32 ^ (c + M + 1) := by
        rw [Nat.pow_add]
      rw [eL, eR] at hdense
      exact Nat.lt_of_mul_lt_mul_right hdense
    have hle := hHits_le i hi
    have hmul : R * sumBelow (fun k => if iOf k = i then 1 else 0)
          (32 ^ r0)
        ≤ R * rayCount (n i) (s i) (r0 + (c + M + 1)) :=
      Nat.mul_le_mul_left _ hle
    omega
  -- Partition: hits sum to 32^r0.
  have hpart : sumBelow (fun i =>
        sumBelow (fun k => if iOf k = i then 1 else 0) (32 ^ r0)) R
      = 32 ^ r0 := by
    rw [sumBelow_swap]
    have hcong : sumBelow (fun k =>
          sumBelow (fun i => if iOf k = i then 1 else 0) R) (32 ^ r0)
        = sumBelow (fun _ => 1) (32 ^ r0) := by
      apply sumBelow_congr
      intro k _
      exact sumBelow_indicator_eq_one (hiOf k)
    rw [hcong, sumBelow_const, Nat.mul_one]
  -- Sum the per-ray bounds: R * 32^r0 < R * 32^r0.
  have hsum_lt : sumBelow (fun i =>
        R * sumBelow (fun k => if iOf k = i then 1 else 0)
          (32 ^ r0)) R
      < R * 32 ^ r0 :=
    sumBelow_lt_of_forall_lt hR hHits_lt
  have hsum_eq : sumBelow (fun i =>
        R * sumBelow (fun k => if iOf k = i then 1 else 0)
          (32 ^ r0)) R
      = R * 32 ^ r0 := by
    rw [sumBelow_const_mul, hpart]
  omega

/-- **Not periodic.** A nonempty finite ray union is not
`M`-periodic for any `M > 0`: periodicity would put the whole AP
`c + M*k` inside the union. -/
theorem finite_ray_union_not_periodic {R c M : Nat} (hM : 0 < M)
    (n s b d : Nat → Nat)
    (hs : ∀ i, i < R → 0 < s i) (hd : ∀ i, i < R → 0 < d i)
    (hc : RayUnion R n s b d c)
    (hper : ∀ x, RayUnion R n s b d x → RayUnion R n s b d (x + M)) :
    False := by
  apply finite_ray_union_no_ap hM n s b d hs hd
  intro k
  induction k with
  | zero =>
    have e : c + M * 0 = c := by simp
    rw [e]
    exact hc
  | succ k ih =>
    have e : c + M * (k + 1) = (c + M * k) + M := by
      simp only [Nat.mul_add, Nat.mul_one]
      omega
    rw [e]
    exact hper _ ih

#print axioms rayCount_density
#print axioms finite_ray_union_no_ap
#print axioms finite_ray_union_not_periodic

end LemmaD
