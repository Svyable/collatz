import Mathlib.Tactic

/-
Substitution parity itineraries — formal core (Mathlib tactics; standard-axiom audit at end).

Audit target (Sven, Dec 11 2026, generalizing Sharpe's Rung1 word
σ : 1 ↦ 110, 0 ↦ 011): a binary substitution whose two blocks are
distinct, of the same length L and the same number r of ones, has no
non-eventually-periodic fixed word that is a Terras parity itinerary,
even after dropping a finite prefix.

This file formalizes the exact finite core of that claim:
  * block correction terms d_A ≠ d_B for distinct equal-ones blocks
    (`dFun_injective` — parity of d reads off the first letter);
  * the block prefix formula for ones-count and correction term
    (`block_prefix_formula`), affine in the homogenised prefix sum
    `preS w (2^L) (3^r) M` of the generating series at α = 2^L / 3^r;
  * the itinerary link divisibility for every shift s
    (`itinerary_link`), the finite form of "itinerary ⇒ F(α) rational";
  * the abstract Mahler height/valuation contradiction
    (`mahler_contradiction`).

NOT formalized here (written audit in README.md): Padé auxiliary
existence, the Mahler transformation height/valuation estimates, and
"rational generating series ⇒ eventually periodic". No claim that any
residual Collatz family has substitution structure.
-/

namespace SubstitutionItinerary

/-! ## Word quantities -/

/-- Ones among the first `T` letters. -/
def wordJ (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | T + 1 => wordJ u T + u T

/-- Correction term `Σ_{i<T, u_i=1} 2^i 3^(#ones of u in (i,T))`,
computed by appending letters at the back. -/
def wordD (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | T + 1 => 3 ^ u T * wordD u T + 2 ^ T * u T

/-- Homogenised prefix sum `Σ_{q<M} w_q a^q b^(M-1-q)`. -/
def preS (w : ℕ → ℕ) (a b : ℤ) : ℕ → ℤ
  | 0 => 0
  | M + 1 => b * preS w a b M + (w M : ℤ) * a ^ M

/-- Homogenised geometric sum `Σ_{q<M} a^q b^(M-1-q)`. -/
def geomS (a b : ℤ) : ℕ → ℤ
  | 0 => 0
  | M + 1 => b * geomS a b M + a ^ M

theorem geomS_mul (a b : ℤ) : ∀ M, (b - a) * geomS a b M = b ^ M - a ^ M := by
  intro M
  induction M with
  | zero => simp [geomS]
  | succ M ih =>
    simp only [geomS, pow_succ]
    linear_combination b * ih

theorem wordJ_ext {u v : ℕ → ℕ} : ∀ T, (∀ t, t < T → u t = v t) →
    wordJ u T = wordJ v T := by
  intro T
  induction T with
  | zero => intro _; rfl
  | succ T ih =>
    intro h
    simp only [wordJ, ih (fun t ht => h t (by omega)), h T (by omega)]

theorem wordD_ext {u v : ℕ → ℕ} : ∀ T, (∀ t, t < T → u t = v t) →
    wordD u T = wordD v T := by
  intro T
  induction T with
  | zero => intro _; rfl
  | succ T ih =>
    intro h
    simp only [wordD, ih (fun t ht => h t (by omega)), h T (by omega)]

theorem wordJ_add (u : ℕ → ℕ) (s : ℕ) : ∀ T,
    wordJ u (s + T) = wordJ u s + wordJ (fun t => u (s + t)) T := by
  intro T
  induction T with
  | zero => simp [wordJ]
  | succ T ih =>
    rw [show s + (T + 1) = (s + T) + 1 by omega]
    simp only [wordJ]
    rw [ih]
    omega

theorem wordD_add (u : ℕ → ℕ) (s : ℕ) : ∀ T,
    wordD u (s + T) =
      3 ^ wordJ (fun t => u (s + t)) T * wordD u s +
        2 ^ s * wordD (fun t => u (s + t)) T := by
  intro T
  induction T with
  | zero => simp [wordD, wordJ]
  | succ T ih =>
    rw [show s + (T + 1) = (s + T) + 1 by omega]
    have hJ : wordJ (fun t => u (s + t)) (T + 1) =
        wordJ (fun t => u (s + t)) T + u (s + T) := rfl
    simp only [wordD]
    rw [ih, hJ, pow_add, pow_add]
    ring

/-! ## Block correction term and its injectivity -/

/-- Ones in a block `blk` of length `L` (front-recursive form). -/
def sumOnes (blk : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => sumOnes blk L + blk L

theorem sumOnes_succ_front (blk : ℕ → ℕ) : ∀ L,
    sumOnes blk (L + 1) = blk 0 + sumOnes (fun j => blk (j + 1)) L := by
  intro L
  induction L generalizing blk with
  | zero => simp [sumOnes]
  | succ L ih =>
    have h1 : sumOnes blk (L + 1 + 1) = sumOnes blk (L + 1) + blk (L + 1) := rfl
    have h2 : sumOnes (fun j => blk (j + 1)) (L + 1) =
        sumOnes (fun j => blk (j + 1)) L + blk (L + 1) := rfl
    rw [h1, ih, h2]
    omega

/-- Block correction term, front-recursive:
`d(x·xs) = x·3^(ones xs) + 2·d(xs)`. -/
def dFun (blk : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => blk 0 * 3 ^ sumOnes (fun j => blk (j + 1)) L +
      2 * dFun (fun j => blk (j + 1)) L

theorem sumOnes_eq_wordJ (blk : ℕ → ℕ) : ∀ L, sumOnes blk L = wordJ blk L := by
  intro L
  induction L with
  | zero => rfl
  | succ L ih => simp only [sumOnes, wordJ, ih]

theorem dFun_eq_wordD (blk : ℕ → ℕ) : ∀ L, dFun blk L = wordD blk L := by
  intro L
  induction L generalizing blk with
  | zero => rfl
  | succ L ih =>
    have h1 : dFun blk (L + 1) =
        blk 0 * 3 ^ wordJ (fun j => blk (j + 1)) L +
          2 * wordD (fun j => blk (j + 1)) L := by
      simp only [dFun, ih, sumOnes_eq_wordJ]
    have h2 : wordD blk (L + 1) =
        blk 0 * 3 ^ wordJ (fun j => blk (j + 1)) L +
          2 * wordD (fun j => blk (j + 1)) L := by
      have h := wordD_add blk 1 L
      have hshift : (fun t => blk (1 + t)) = (fun j => blk (j + 1)) := by
        funext j; congr 1; omega
      rw [hshift, show 1 + L = L + 1 by omega] at h
      have hblk1 : wordD blk 1 = blk 0 := by simp [wordD]
      rw [hblk1] at h
      rw [h]
      ring
    rw [h1, h2]

theorem three_pow_mod_two : ∀ n, 3 ^ n % 2 = 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]

/-- Distinct blocks of the same length and same ones-count have distinct
correction terms. Parity of `d` reads off the first letter, then recurse.
This is the point where "distinct + equal ones" is used: the link
coefficient `d_B - d_A` below is nonzero. -/
theorem dFun_injective : ∀ (L : ℕ) (a b : ℕ → ℕ),
    (∀ j, j < L → a j ≤ 1) → (∀ j, j < L → b j ≤ 1) →
    sumOnes a L = sumOnes b L → dFun a L = dFun b L →
    ∀ j, j < L → a j = b j := by
  intro L
  induction L with
  | zero => intro a b _ _ _ _ j hj; omega
  | succ L ih =>
    intro a b ha hb hsum hd j hj
    have ha0 := ha 0 (by omega)
    have hb0 := hb 0 (by omega)
    have hsum' : sumOnes (fun j => a (j + 1)) L =
        sumOnes (fun j => b (j + 1)) L ∨ a 0 ≠ b 0 := by
      by_cases h : a 0 = b 0
      · left
        rw [sumOnes_succ_front, sumOnes_succ_front, h] at hsum
        omega
      · right; exact h
    -- parity of dFun reads off the first letter
    have hpar : a 0 % 2 = b 0 % 2 := by
      have e1 : dFun a (L + 1) % 2 = a 0 % 2 := by
        have hodd := three_pow_mod_two (sumOnes (fun j => a (j + 1)) L)
        simp only [dFun]
        rcases (by omega : a 0 = 0 ∨ a 0 = 1) with h | h <;> rw [h] <;> omega
      have e2 : dFun b (L + 1) % 2 = b 0 % 2 := by
        have hodd := three_pow_mod_two (sumOnes (fun j => b (j + 1)) L)
        simp only [dFun]
        rcases (by omega : b 0 = 0 ∨ b 0 = 1) with h | h <;> rw [h] <;> omega
      rw [← e1, ← e2, hd]
    have hab0 : a 0 = b 0 := by omega
    rcases hsum' with hsum' | hne
    · have hd' : dFun (fun j => a (j + 1)) L = dFun (fun j => b (j + 1)) L := by
        simp only [dFun] at hd
        rw [hab0, hsum'] at hd
        omega
      rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · rw [hj0]; exact hab0
      · have := ih (fun j => a (j + 1)) (fun j => b (j + 1))
          (fun j hj => ha (j + 1) (by omega))
          (fun j hj => hb (j + 1) (by omega)) hsum' hd' (j - 1) (by omega)
        simpa [show j - 1 + 1 = j by omega] using this
    · exact absurd hab0 hne

/-! ## Block prefix formula -/

/-- A word `w` fixed by the substitution `0 ↦ a`, `1 ↦ b` (blocks of
length `L`, each with `r` ones): prefixes of length `L*M` have exactly
`r*M` ones and correction term affine in `preS w (2^L) (3^r) M`. -/
theorem block_prefix_formula {w a b : ℕ → ℕ} {L r : ℕ}
    (hw : ∀ q, w q ≤ 1)
    (_ha : ∀ j, j < L → a j ≤ 1) (_hb : ∀ j, j < L → b j ≤ 1)
    (har : sumOnes a L = r) (hbr : sumOnes b L = r)
    (hsub : ∀ q j, j < L → w (L * q + j) = if w q = 0 then a j else b j) :
    ∀ M, wordJ w (L * M) = r * M ∧
      (wordD w (L * M) : ℤ) =
        (dFun a L : ℤ) * geomS (2 ^ L) (3 ^ r) M +
          ((dFun b L : ℤ) - dFun a L) * preS w (2 ^ L) (3 ^ r) M := by
  intro M
  induction M with
  | zero => simp [wordJ, wordD, geomS, preS]
  | succ M ih =>
    obtain ⟨ihJ, ihD⟩ := ih
    have hsplit : L * (M + 1) = L * M + L := by ring
    -- the next chunk is the block selected by w M
    have hchunk : ∀ j, j < L → w (L * M + j) = if w M = 0 then a j else b j :=
      fun j hj => hsub M j hj
    have hJchunk : wordJ (fun t => w (L * M + t)) L = r := by
      by_cases hM : w M = 0
      · have e : wordJ (fun t => w (L * M + t)) L = wordJ a L :=
          wordJ_ext L (fun j hj => by rw [hchunk j hj, if_pos hM])
        rw [e, ← sumOnes_eq_wordJ, har]
      · have e : wordJ (fun t => w (L * M + t)) L = wordJ b L :=
          wordJ_ext L (fun j hj => by rw [hchunk j hj, if_neg hM])
        rw [e, ← sumOnes_eq_wordJ, hbr]
    have hDchunk : (wordD (fun t => w (L * M + t)) L : ℤ) =
        (dFun a L : ℤ) + (w M : ℤ) * ((dFun b L : ℤ) - dFun a L) := by
      have hwM := hw M
      by_cases hM : w M = 0
      · have e : wordD (fun t => w (L * M + t)) L = wordD a L :=
          wordD_ext L (fun j hj => by rw [hchunk j hj, if_pos hM])
        rw [e, ← dFun_eq_wordD, hM]
        simp
      · have hwM1 : w M = 1 := by omega
        have e : wordD (fun t => w (L * M + t)) L = wordD b L :=
          wordD_ext L (fun j hj => by rw [hchunk j hj, if_neg hM])
        rw [e, ← dFun_eq_wordD, hwM1]
        push_cast
        ring
    constructor
    · rw [hsplit, wordJ_add, ihJ, hJchunk]
      ring
    · have hD : wordD w (L * (M + 1)) =
          3 ^ r * wordD w (L * M) + 2 ^ (L * M) * wordD (fun t => w (L * M + t)) L := by
        rw [hsplit, wordD_add, hJchunk]
      have hgeom : geomS ((2 : ℤ) ^ L) (3 ^ r) (M + 1) =
          3 ^ r * geomS (2 ^ L) (3 ^ r) M + (2 ^ L) ^ M := rfl
      have hpre : preS w ((2 : ℤ) ^ L) (3 ^ r) (M + 1) =
          3 ^ r * preS w (2 ^ L) (3 ^ r) M + (w M : ℤ) * (2 ^ L) ^ M := rfl
      rw [hD]
      push_cast
      rw [ihD, hDchunk, hgeom, hpre]
      have hpow : ((2 : ℤ) ^ (L * M)) = (2 ^ L) ^ M := by
        rw [← pow_mul, Nat.mul_comm]
      rw [hpow]
      ring

/-! ## Terras iteration and the itinerary link -/

/-- Shortcut (Terras) Collatz step. -/
def step (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def iter : ℕ → ℕ → ℕ
  | 0, n => n
  | T + 1, n => step (iter T n)

theorem two_mul_step (m : ℕ) :
    2 * step m = 3 ^ (m % 2) * m + m % 2 := by
  unfold step
  by_cases h : m % 2 = 0
  · rw [if_pos h, h]
    simp
    omega
  · have h1 : m % 2 = 1 := by omega
    rw [if_neg h, h1]
    simp
    omega

/-- Exact orbit formula along a prescribed itinerary word. -/
theorem iter_exact {u : ℕ → ℕ} (n : ℕ) : ∀ T,
    (∀ t, t < T → iter t n % 2 = u t) →
    2 ^ T * iter T n = 3 ^ wordJ u T * n + wordD u T := by
  intro T
  induction T with
  | zero => intro _; simp [iter, wordJ, wordD]
  | succ T ih =>
    intro h
    have ih' := ih (fun t ht => h t (by omega))
    have hT : iter T n % 2 = u T := h T (by omega)
    have hstep := two_mul_step (iter T n)
    rw [hT] at hstep
    have e1 : iter (T + 1) n = step (iter T n) := rfl
    have e2 : wordJ u (T + 1) = wordJ u T + u T := rfl
    have e3 : wordD u (T + 1) = 3 ^ u T * wordD u T + 2 ^ T * u T := rfl
    rw [e1, e2, e3, pow_succ, pow_add]
    -- multiply ih' by 3^(u T) and hstep by 2^T, then combine
    have key1 : 3 ^ u T * (2 ^ T * iter T n) =
        3 ^ u T * (3 ^ wordJ u T * n + wordD u T) := by rw [ih']
    have key2 : 2 ^ T * (2 * step (iter T n)) =
        2 ^ T * (3 ^ u T * iter T n + u T) := by rw [hstep]
    have hpow : (2 : ℕ) ^ T * 2 = 2 * 2 ^ T := by ring
    linear_combination key1 + key2

/-- THE LINK, finite form, every shift `s`: if the itinerary of `n` is
the `s`-shift of the substitution fixed word `w`, then for `s ≤ L*M`

  `2^(L*M) ∣ 3^(wordJ w s) * (d_A·geomS + (d_B-d_A)·preS w (2^L) (3^r) M)
             + 3^(r*M) * (2^s·n - wordD w s)`.

Since `d_B ≠ d_A` (`dFun_injective`), this is the finite shadow of
"`F(2^L/3^r)` is rational", the input to the Mahler step. -/
theorem itinerary_link {w a b : ℕ → ℕ} {L r : ℕ}
    (hw : ∀ q, w q ≤ 1)
    (ha : ∀ j, j < L → a j ≤ 1) (hb : ∀ j, j < L → b j ≤ 1)
    (har : sumOnes a L = r) (hbr : sumOnes b L = r)
    (hsub : ∀ q j, j < L → w (L * q + j) = if w q = 0 then a j else b j)
    (n s M : ℕ) (hsM : s ≤ L * M)
    (hit : ∀ t, iter t n % 2 = w (s + t)) :
    (2 : ℤ) ^ (L * M) ∣
      3 ^ wordJ w s * ((dFun a L : ℤ) * geomS (2 ^ L) (3 ^ r) M +
          ((dFun b L : ℤ) - dFun a L) * preS w (2 ^ L) (3 ^ r) M) +
        3 ^ (r * M) * (2 ^ s * n - wordD w s) := by
  obtain ⟨hJM, hDM⟩ := block_prefix_formula hw ha hb har hbr hsub M
  obtain ⟨T, hT⟩ : ∃ T, L * M = s + T := ⟨L * M - s, by omega⟩
  -- decomposition of the length-L*M prefix at s
  have hJsplit : wordJ w (L * M) =
      wordJ w s + wordJ (fun t => w (s + t)) T := by
    rw [hT]; exact wordJ_add w s T
  have hDsplit : wordD w (L * M) =
      3 ^ wordJ (fun t => w (s + t)) T * wordD w s +
        2 ^ s * wordD (fun t => w (s + t)) T := by
    rw [hT]; exact wordD_add w s T
  -- exact orbit formula over T steps along the shifted word
  have hexact := iter_exact (u := fun t => w (s + t)) n T (fun t _ => hit t)
  -- exponent bookkeeping: wordJ (shift) T = r*M - wordJ w s
  have hJshift : wordJ w s + wordJ (fun t => w (s + t)) T = r * M := by
    rw [← hJsplit, hJM]
  refine ⟨3 ^ wordJ w s * iter T n, ?_⟩
  have hexactZ : (2 : ℤ) ^ T * iter T n =
      3 ^ wordJ (fun t => w (s + t)) T * n + wordD (fun t => w (s + t)) T := by
    exact_mod_cast hexact
  have hDsplitZ : (wordD w (L * M) : ℤ) =
      3 ^ wordJ (fun t => w (s + t)) T * wordD w s +
        2 ^ s * wordD (fun t => w (s + t)) T := by
    exact_mod_cast hDsplit
  have hpow2 : (2 : ℤ) ^ (L * M) = 2 ^ s * 2 ^ T := by
    rw [hT, pow_add]
  have hpow3 : (3 : ℤ) ^ (r * M) =
      3 ^ wordJ w s * 3 ^ wordJ (fun t => w (s + t)) T := by
    rw [← hJshift, pow_add]
  rw [hpow2, hpow3, ← hDM]
  linear_combination
    -((3 : ℤ) ^ wordJ w s * 2 ^ s) * hexactZ + (3 : ℤ) ^ wordJ w s * hDsplitZ

/-! ## Abstract Mahler contradiction -/

/-- If a nonzero integer is divisible by `2^A` but bounded by `C·3^B`
with `C·3^B < 2^A`, contradiction. The Mahler step (written audit)
supplies such an integer: valuation `~N·L^(k+1)` versus height
`~3^(r·L^k·(D+3))`, and `N ≈ 2D` (linear auxiliary) already beats
`r·log₂3 < L·log₂3 < 2L` for large `D`. -/
theorem mahler_contradiction {x A B C : ℕ} (hx : 0 < x)
    (hdvd : 2 ^ A ∣ x) (hbound : x ≤ C * 3 ^ B)
    (hgap : C * 3 ^ B < 2 ^ A) : False := by
  have h1 : 2 ^ A ≤ x := Nat.le_of_dvd hx hdvd
  omega

/-- Exponent margin, worst case `r = L - 1`: some auxiliary degree `D`
makes the linear-auxiliary valuation exponent beat the height exponent,
as an exact integer inequality `3^((L-1)(D+3)) < 2^(2·D·L)` for `L ≥ 2`
(witnessed in the replay for `L ≤ 60`; here the `L = 3, r = 2` Sharpe
case is checked by `decide`-free computation). -/
theorem sharpe_exponent_margin : 3 ^ (2 * (4 + 3)) < 2 ^ (2 * 4 * 3) := by
  norm_num

#print axioms dFun_injective
#print axioms block_prefix_formula
#print axioms itinerary_link
#print axioms mahler_contradiction

end SubstitutionItinerary
