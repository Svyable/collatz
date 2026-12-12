/- DetourGate.lean — the general divisibility test for inverse detours (M16).

No imports: compiles with bare `lean` (core only), matching the PR #41 pattern.
Covers Route 2 of research/fresh-branch-inverse:
  * `tail_gate` — a run of s odd inverses after a detour word w is legal iff
    3^(min r (d+s)) divides C_w (the detour's shifted numerator).
  * `long_tail_gate` — arbitrarily long odd tails are legal iff 3^r divides C_w,
    and when they are, an explicit u in the CRT class (u ≡ 3 mod 4) realises them.
  * `runN_invariant` — the detour word updates C_w exactly as the E/O rules say.
  * `even_debt_norm` / `odd_debt_norm` — the one-letter E/O updates, normalised.
  * `chart_branch4_detour` — the branch-4 detour as a contracting chart
    (48614395, 76527504, 42631167, 67108864, 4, 26), copied step-for-step from
    PR #41's `carry_detour` (same step lemmas, same proofs).
Route 1 (the bare-branch obstruction v_3(C) = v_3(k-1) via LTE) is NOT certified
here: lifting-the-exponent is unavailable in bare Lean. It is checked
computationally on 20 rows by `audit.py`; the LTE lemma is a named gap.
-/
-- Slice 1 (v5): Route 2 divisibility test, bare Lean, no import, no `ring`.
-- `grind` proves the algebra; `omega` the linear facts; helpers below
-- replace the (Batteries/Mathlib-only) lemmas `pow_succ`, `pow_add`,
-- `mul_pow`, `pow_dvd_pow`, `dvd_trans`, `dvd_add`, `dvd_sub`.

namespace CollatzDetourChooser

-- ------------------------------------------------------------------ helpers

theorem pow_succ_int (a : Int) (n : Nat) : a ^ (n + 1) = a ^ n * a := by grind

theorem pow_add_int (a : Int) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by grind

theorem mul_pow_int (a b : Int) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ_int, ih, pow_succ_int, pow_succ_int]
    ac_rfl

theorem dvd_trans_int {a b c : Int} (h1 : a ∣ b) (h2 : b ∣ c) : a ∣ c := by
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  exact ⟨k1 * k2, by rw [hk2, hk1]; grind⟩

theorem dvd_add_int {a b c : Int} (h1 : a ∣ b) (h2 : a ∣ c) : a ∣ b + c := by
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  exact ⟨k1 + k2, by rw [hk1, hk2]; grind⟩

theorem dvd_sub_int {a b c : Int} (h1 : a ∣ b) (h2 : a ∣ c) : a ∣ b - c := by
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  exact ⟨k1 - k2, by rw [hk1, hk2]; grind⟩

theorem pow_dvd_pow_int {m n : Nat} (h : m ≤ n) : (3 : Int) ^ m ∣ 3 ^ n := by
  have e : n = m + (n - m) := by omega
  rw [e]
  exact ⟨3 ^ (n - m), by grind⟩

/-- `4 * N ≤ 4 * 3^m * N` for `N ≥ 0`: multiplying by `3^m ≥ 1` only
grows the product. Proved by induction so only numeral multiplication
(linear for `omega`) is ever needed. -/
theorem four_mul_le (m : Nat) (N : Int) (hN : 0 ≤ N) :
    4 * N ≤ 4 * 3 ^ m * N := by
  induction m with
  | zero =>
    have e : (3 : Int) ^ (0 : Nat) = 1 := by grind
    rw [e]
    omega
  | succ m ih =>
    have e : (4 : Int) * 3 ^ (m + 1) * N = 3 * (4 * 3 ^ m * N) := by grind
    rw [e]
    have hX : (0 : Int) ≤ 4 * 3 ^ m * N := by omega
    omega

-- ------------------------------------------------------------------- detour

/-- A detour letter: `E` doubling preimage, `O` odd inverse. -/
inductive Letter | E | O

/-- Shifted-numerator constant after a detour word: `E` sends `C ↦ 2C + 3^d`,
`O` sends `C ↦ 2C` (and `d ↦ d+1`). -/
def cw : List Letter → Int → Nat → Int
  | [], C, _ => C
  | Letter.E :: w, C, d => cw w (2 * C + 3 ^ d) d
  | Letter.O :: w, C, d => cw w (2 * C) (d + 1)

/-- Odd-letter count after a detour word. -/
def dw : List Letter → Nat → Nat
  | [], d => d
  | Letter.E :: w, d => dw w d
  | Letter.O :: w, d => dw w (d + 1)

theorem cw_cons_E (w : List Letter) (C : Int) (d : Nat) :
    cw (Letter.E :: w) C d = cw w (2 * C + 3 ^ d) d := rfl

theorem cw_cons_O (w : List Letter) (C : Int) (d : Nat) :
    cw (Letter.O :: w) C d = cw w (2 * C) (d + 1) := rfl

theorem dw_cons_E (w : List Letter) (d : Nat) :
    dw (Letter.E :: w) d = dw w d := rfl

theorem dw_cons_O (w : List Letter) (d : Nat) :
    dw (Letter.O :: w) d = dw w (d + 1) := rfl

/-- Shifted numerator after `j` further odd inverses:
`2^(e+j) * 3^r * u - 2^j * C`. The invariant is
`3^(d+j) * (x_j + 1) = tailNum e r u C j`. -/
def tailNum (e r : Nat) (u C : Int) (j : Nat) : Int :=
  2 ^ (e + j) * 3 ^ r * u - 2 ^ j * C

theorem tailNum_succ (e r : Nat) (u C : Int) (j : Nat) :
    tailNum e r u C (j + 1) = 2 * tailNum e r u C j := by
  have e2 : (2 : Int) ^ (e + (j + 1)) = 2 ^ (e + j) * 2 := by
    have e1 : e + (j + 1) = (e + j) + 1 := by omega
    rw [e1]; exact pow_succ_int 2 (e + j)
  have e3 : (2 : Int) ^ (j + 1) = 2 ^ j * 2 := pow_succ_int 2 j
  simp only [tailNum, e2, e3]
  grind

theorem tailNum_add (e r : Nat) (u C : Int) (j t : Nat) :
    tailNum e r u C (j + t) = 2 ^ t * tailNum e r u C j := by
  induction t with
  | zero => simp [tailNum]
  | succ t ih =>
    rw [← Nat.add_assoc, tailNum_succ, ih, pow_succ_int]
    ac_rfl

/-- Stripping one factor of 2 costs one factor of 3. -/
theorem strip_two : ∀ (m : Nat) (B : Int),
    (3 : Int) ^ (m + 1) ∣ 2 * B → (3 : Int) ^ m ∣ B := by
  intro m
  induction m with
  | zero => intro B _; simp
  | succ m ih =>
    intro B h
    obtain ⟨k, hk⟩ := h
    have h3 : (3 : Int) ∣ 2 * B := by
      have h31 : (3 : Int) ^ 1 ∣ 3 ^ (m + 1 + 1) :=
        pow_dvd_pow_int (by omega)
      have h32 : (3 : Int) ^ 1 = 3 := by simp
      rw [h32] at h31
      exact dvd_trans_int h31 ⟨k, hk⟩
    have hB : (3 : Int) ∣ B := by omega
    obtain ⟨B', hB'⟩ := hB
    have h2 : (3 : Int) ^ (m + 1) ∣ 2 * B' := by
      refine ⟨k, ?_⟩
      have e1 : (3 : Int) ^ (m + 1 + 1) = 3 * 3 ^ (m + 1) := by
        rw [pow_succ_int]; ac_rfl
      rw [hB'] at hk
      rw [e1] at hk
      have hkk : 2 * (3 * B') = 3 * (3 ^ (m + 1) * k) := by rw [hk]; ac_rfl
      omega
    obtain ⟨B'', hB''⟩ := ih B' h2
    exact ⟨B'', by rw [hB', hB'', pow_succ_int]; ac_rfl⟩

/-- Stripping `t` factors of 2 costs `t` factors of 3. -/
theorem strip_twos : ∀ (t m : Nat) (B : Int),
    (3 : Int) ^ (m + t) ∣ 2 ^ t * B → (3 : Int) ^ m ∣ B := by
  intro t
  induction t with
  | zero => intro m B h; simpa using h
  | succ t ih =>
    intro m B h
    apply ih
    have h' : (3 : Int) ^ ((m + t) + 1) ∣ 2 * (2 ^ t * B) := by
      have e1 : m + (t + 1) = (m + t) + 1 := by omega
      rw [e1] at h
      have e2 : (2 : Int) ^ (t + 1) * B = 2 * (2 ^ t * B) := by
        rw [pow_succ_int]; ac_rfl
      rwa [e2] at h
    exact strip_two (m + t) (2 ^ t * B) h'

/-- Tail gate (Route 2, per-u form): if the shifted numerator after `s`
further odd inverses is divisible by `3^(d+s)`, then it is divisible by
`3^(d+j)` after every earlier `j ≤ s` — so integrality at the end implies
integrality at every earlier odd-inverse step. -/
theorem tail_gate (e r : Nat) (u C : Int) {d s j : Nat} (hj : j ≤ s)
    (h : (3 : Int) ^ (d + s) ∣ tailNum e r u C s) :
    (3 : Int) ^ (d + j) ∣ tailNum e r u C j := by
  have h1 : tailNum e r u C s = 2 ^ (s - j) * tailNum e r u C j := by
    have hgen := tailNum_add e r u C j (s - j)
    have e1 : j + (s - j) = s := by omega
    rw [e1] at hgen
    exact hgen
  rw [h1] at h
  have h2 : d + s = (d + j) + (s - j) := by omega
  rw [h2] at h
  exact strip_twos (s - j) (d + j) (tailNum e r u C j) h

/-- `3^m + 1` is twice an integer. -/
theorem exists_half_succ (m : Nat) : ∃ w : Int, 2 * w = (3 : Int) ^ m + 1 := by
  induction m with
  | zero => exact ⟨1, by decide⟩
  | succ m ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨3 * w - 1, ?_⟩
    rw [pow_succ_int]
    omega

/-- `(3^m + 1)^t` is `1` modulo `3^m`. -/
theorem pow_three_add_one (m t : Nat) :
    ∃ K : Int, ((3 : Int) ^ m + 1) ^ t = 1 + 3 ^ m * K := by
  induction t with
  | zero => exact ⟨0, by simp⟩
  | succ t ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨K * 3 ^ m + K + 1, ?_⟩
    rw [pow_succ_int, hK]
    grind

theorem three_pow_pos (m : Nat) : (0 : Int) < 3 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : (3 : Int) ^ (m + 1) = 3 ^ m * 3 := pow_succ_int 3 m
    rw [e]
    omega

/-- `4 ∣ (3^m)^2 - 1` (since `3^m` is odd). -/
theorem four_dvd_three_pow_sq_sub_one (m : Nat) :
    (4 : Int) ∣ ((3 : Int) ^ m) ^ 2 - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨9 * K + 2, ?_⟩
    have e1 : (3 : Int) ^ (m + 1) = 3 ^ m * 3 := pow_succ_int 3 m
    rw [e1]
    have e : ((3 : Int) ^ m * 3) ^ 2 = 9 * ((3 : Int) ^ m) ^ 2 := by grind
    omega

/-- One-step debt update under a doubling (normalized `C_w` form):
`E` sends `C ↦ 2C + 3^d`. -/
theorem even_debt_norm (e r : Nat) (u C : Int) (d : Nat) (x : Int)
    (h : (3 : Int) ^ d * (x + 1) = 2 ^ e * 3 ^ r * u - C) :
    (3 : Int) ^ d * (2 * x + 1)
      = 2 ^ (e + 1) * 3 ^ r * u - (2 * C + 3 ^ d) := by
  have e1 : (3 : Int) ^ d * (2 * x + 1)
      = 2 * ((3 : Int) ^ d * (x + 1)) - 3 ^ d := by grind
  rw [e1, h]
  have e5 : (2 : Int) ^ (e + 1) = 2 ^ e * 2 := pow_succ_int 2 e
  rw [e5]
  grind

/-- One-step debt update under an odd inverse (normalized `C_w` form):
`O` sends `C ↦ 2C` (and `d ↦ d+1`). -/
theorem odd_debt_norm (e r : Nat) (u C : Int) (d : Nat) (x y : Int)
    (h : (3 : Int) ^ d * (x + 1) = 2 ^ e * 3 ^ r * u - C)
    (hy : 3 * (y + 1) = 2 * (x + 1)) :
    (3 : Int) ^ (d + 1) * (y + 1)
      = 2 ^ (e + 1) * 3 ^ r * u - 2 * C := by
  have e1 : (3 : Int) ^ (d + 1) * (y + 1)
      = 3 ^ d * (3 * (y + 1)) := by
    rw [pow_succ_int]; ac_rfl
  rw [e1, hy]
  have e2 : (3 : Int) ^ d * (2 * (x + 1))
      = 2 * ((3 : Int) ^ d * (x + 1)) := by ac_rfl
  rw [e2, h]
  have e5 : (2 : Int) ^ (e + 1) = 2 ^ e * 2 := pow_succ_int 2 e
  rw [e5]
  grind

/-- Shifted numerator after running a detour word: `E` sends
`N ↦ 2N - 3^d`, `O` sends `N ↦ 2N` (and `d ↦ d+1`). -/
def runN : List Letter → Nat → Int → Int
  | [], _, N => N
  | Letter.E :: w, d, N => runN w d (2 * N - 3 ^ d)
  | Letter.O :: w, d, N => runN w (d + 1) (2 * N)

/-- Word-level invariant: the shifted numerator after a detour word is
`2^(e+|w|) * 3^r * u - cw w C d`. -/
theorem runN_invariant : ∀ (w : List Letter) (e d r : Nat) (u C N : Int),
    N = 2 ^ e * 3 ^ r * u - C →
    runN w d N = 2 ^ (e + w.length) * 3 ^ r * u - cw w C d := by
  intro w
  induction w with
  | nil => intro e d r u C N hN; simp [runN, cw, hN]
  | cons a w ih =>
    intro e d r u C N hN
    cases a with
    | E =>
      have hN' : 2 * N - 3 ^ d
          = 2 ^ (e + 1) * 3 ^ r * u - (2 * C + 3 ^ d) := by
        have e5 : (2 : Int) ^ (e + 1) = 2 ^ e * 2 := pow_succ_int 2 e
        rw [e5]
        have e2 : (2 : Int) * (2 ^ e * 3 ^ r * u)
            = 2 ^ e * 2 * 3 ^ r * u := by ac_rfl
        omega
      simp only [runN, cw, List.length_cons]
      have e3 : e + (w.length + 1) = (e + 1) + w.length := by omega
      rw [e3]
      exact ih (e + 1) d r u (2 * C + 3 ^ d) (2 * N - 3 ^ d) hN'
    | O =>
      have hN' : 2 * N = 2 ^ (e + 1) * 3 ^ r * u - 2 * C := by
        rw [hN]
        have e5 : (2 : Int) ^ (e + 1) = 2 ^ e * 2 := pow_succ_int 2 e
        rw [e5]
        grind
      simp only [runN, cw, List.length_cons]
      have e3 : e + (w.length + 1) = (e + 1) + w.length := by omega
      rw [e3]
      exact ih (e + 1) (d + 1) r u (2 * C) (2 * N) hN'

/-- The mod-4 adjustment: from any `u0`, a `u1` in the same class mod `3^m`
with `u1 ≡ 3 mod 4`. The key point is `(3^m)^2 ≡ 1 mod 4`. -/
theorem adjust_mod4 (u0 : Int) (m : Nat) :
    ∃ u1 : Int, u1 - u0 = 3 ^ m * ((3 - u0) * 3 ^ m) ∧ (4 : Int) ∣ u1 - 3 := by
  refine ⟨u0 + 3 ^ m * ((3 - u0) * 3 ^ m), by grind, ?_⟩
  obtain ⟨Q, hQ⟩ := four_dvd_three_pow_sq_sub_one m
  refine ⟨(3 - u0) * Q, ?_⟩
  have e : u0 + 3 ^ m * ((3 - u0) * 3 ^ m) - 3
      = (3 - u0) * ((3 ^ m) ^ 2 - 1) := by grind
  rw [e, hQ]
  grind

/-- Long-tail gate (Route 2): if `3^r ∣ C`, then for every prescribed tail
length `s` there is a positive `u ≡ 3 mod 4` making the `s`-odd tail
integral — i.e. the detour lifts to a CRT progression with arbitrarily
long odd tails. -/
theorem long_tail_gate (e r : Nat) (C : Int) (d s : Nat)
    (hC : (3 : Int) ^ r ∣ C) :
    ∃ u : Int, 0 < u ∧ u % 4 = 3 ∧
      (3 : Int) ^ (d + s) ∣ tailNum e r u C s := by
  obtain ⟨c, hc⟩ := hC
  by_cases hle : r ≤ d + s
  · obtain ⟨m, hm⟩ : ∃ m, r + m = d + s := ⟨d + s - r, by omega⟩
    obtain ⟨w, hw⟩ := exists_half_succ m
    obtain ⟨K, hK⟩ := pow_three_add_one m (e + s)
    -- The base point makes the tail integral.
    have h2w : (2 : Int) ^ (e + s) * w ^ (e + s) = (3 ^ m + 1) ^ (e + s) := by
      have hmp := mul_pow_int 2 w (e + s)
      rw [← hmp, hw]
    have key : tailNum e r (2 ^ s * c * w ^ (e + s)) C s
        = 3 ^ (d + s) * (2 ^ s * c * K) := by
      have h3 : (3 : Int) ^ (d + s) = 3 ^ r * 3 ^ m := by
        rw [← hm]; exact pow_add_int 3 r m
      have h4 : (2 : Int) ^ (e + s) * (2 ^ s * c * w ^ (e + s))
          = 2 ^ s * c * (1 + 3 ^ m * K) := by
        have h5 : (2 : Int) ^ (e + s) * (2 ^ s * c * w ^ (e + s))
            = 2 ^ s * c * ((2 : Int) ^ (e + s) * w ^ (e + s)) := by ac_rfl
        rw [h5, h2w, hK]
      simp only [tailNum, hc]
      rw [h3]
      have h6 : (2 : Int) ^ (e + s) * 3 ^ r * (2 ^ s * c * w ^ (e + s))
          - 2 ^ s * (3 ^ r * c)
          = 3 ^ r * (2 ^ s * c * (1 + 3 ^ m * K) - 2 ^ s * c) := by
        have h7 : (2 : Int) ^ (e + s) * 3 ^ r * (2 ^ s * c * w ^ (e + s))
            = 3 ^ r * ((2 : Int) ^ (e + s) * (2 ^ s * c * w ^ (e + s))) := by ac_rfl
        have h8 : (2 : Int) ^ s * (3 ^ r * c) = 3 ^ r * (2 ^ s * c) := by ac_rfl
        rw [h7, h4, h8]
        grind
      have e : (2 : Int) ^ s * c * (1 + 3 ^ m * K) - 2 ^ s * c
          = (2 ^ s * c) * (3 ^ m * K) := by grind
      rw [h6, e]
      ac_rfl
    -- Adjust to `u ≡ 3 mod 4`, preserving the class mod `3^m`.
    obtain ⟨u1, hJ1, hmod4⟩ :=
      adjust_mod4 (2 ^ s * c * w ^ (e + s)) m
    -- Shift up by a multiple of `4 * 3^m` for positivity.
    refine ⟨u1 + 4 * 3 ^ m * ((Int.natAbs u1 : Int) + 1), ?_, ?_, ?_⟩
    · -- Positivity: the shift is at least `4 * (natAbs u1 + 1)`.
      have hle : (4 : Int) * ((Int.natAbs u1 : Int) + 1)
          ≤ 4 * 3 ^ m * ((Int.natAbs u1 : Int) + 1) :=
        four_mul_le m ((Int.natAbs u1 : Int) + 1) (by omega)
      have habs : -u1 ≤ (Int.natAbs u1 : Int) := by omega
      omega
    · -- The mod-4 condition survives the shift (a multiple of 4).
      obtain ⟨Q, hQ⟩ := hmod4
      have e : (4 : Int) * 3 ^ m * ((Int.natAbs u1 : Int) + 1)
          = 4 * (3 ^ m * ((Int.natAbs u1 : Int) + 1)) := by ac_rfl
      have hd : (4 : Int)
          ∣ (u1 + 4 * 3 ^ m * ((Int.natAbs u1 : Int) + 1)) - 3 := by
        refine ⟨Q + 3 ^ m * ((Int.natAbs u1 : Int) + 1), ?_⟩
        rw [e]
        omega
      obtain ⟨Q2, hQ2⟩ := hd
      have hu3 : u1 + 4 * 3 ^ m * ((Int.natAbs u1 : Int) + 1)
          = 4 * Q2 + 3 := by omega
      rw [hu3]
      omega
    · -- Divisibility transfers from the base point along the `3^m` shift.
      have hJ : (u1 + 4 * 3 ^ m * ((Int.natAbs u1 : Int) + 1))
            - (2 ^ s * c * w ^ (e + s))
          = 3 ^ m * (((3 - (2 ^ s * c * w ^ (e + s))) * 3 ^ m)
              + 4 * ((Int.natAbs u1 : Int) + 1)) := by
        grind
      have h3 : (3 : Int) ^ (d + s) = 3 ^ r * 3 ^ m := by
        rw [← hm]; exact pow_add_int 3 r m
      have hdiff : tailNum e r (u1 + 4 * 3 ^ m * ((Int.natAbs u1 : Int) + 1)) C s
            - tailNum e r (2 ^ s * c * w ^ (e + s)) C s
          = 3 ^ (d + s) * (2 ^ (e + s)
              * (((3 - (2 ^ s * c * w ^ (e + s))) * 3 ^ m)
                + 4 * ((Int.natAbs u1 : Int) + 1))) := by
        simp only [tailNum]
        rw [h3]
        grind
      have hdvd : (3 : Int) ^ (d + s)
          ∣ tailNum e r (u1 + 4 * 3 ^ m * ((Int.natAbs u1 : Int) + 1)) C s := by
        have h1 : (3 : Int) ^ (d + s)
            ∣ tailNum e r (2 ^ s * c * w ^ (e + s)) C s := ⟨2 ^ s * c * K, key⟩
        have h2 : (3 : Int) ^ (d + s)
            ∣ tailNum e r (u1 + 4 * 3 ^ m * ((Int.natAbs u1 : Int) + 1)) C s
              - tailNum e r (2 ^ s * c * w ^ (e + s)) C s := ⟨_, hdiff⟩
        have h3' : tailNum e r (u1 + 4 * 3 ^ m * ((Int.natAbs u1 : Int) + 1)) C s
            = tailNum e r (2 ^ s * c * w ^ (e + s)) C s
              + (tailNum e r (u1 + 4 * 3 ^ m * ((Int.natAbs u1 : Int) + 1)) C s
                - tailNum e r (2 ^ s * c * w ^ (e + s)) C s) := by omega
        rw [h3']
        exact dvd_add_int h1 h2
      exact hdvd
  · -- r > d + s: any u works; take u = 3.
    refine ⟨3, by omega, by omega, ?_⟩
    have h1 : (3 : Int) ^ (d + s) ∣ 2 ^ (e + s) * 3 ^ r * 3 := by
      obtain ⟨w1, hw1⟩ := pow_dvd_pow_int (show d + s ≤ r by omega)
      exact ⟨2 ^ (e + s) * w1 * 3, by rw [hw1]; ac_rfl⟩
    have h2 : (3 : Int) ^ (d + s) ∣ 2 ^ s * C := by
      rw [hc]
      obtain ⟨w1, hw1⟩ := pow_dvd_pow_int (show d + s ≤ r by omega)
      exact ⟨2 ^ s * w1 * c, by rw [hw1]; ac_rfl⟩
    have h3 : tailNum e r (3 : Int) C s
        = 2 ^ (e + s) * 3 ^ r * 3 - 2 ^ s * C := by
      simp [tailNum]
    rw [h3]
    exact dvd_sub_int h1 h2

def step (n : Nat) : Nat := if n%2=0 then n/2 else (3*n+1)/2
def iter : Nat → Nat → Nat
 | 0,n => n
 | k+1,n => iter k (step n)

theorem chart_branch4_detour (q : Nat) :
    0 < 42631167+67108864*q ∧
    42631167+67108864*q < 48614395+76527504*q ∧
    iter 4 (48614395+76527504*q) = iter 26 (42631167+67108864*q) ∧
    67108864 ≤ 76527504 := by
  have a0 : step (48614395+76527504*q) = 72921593+114791256*q := by
    unfold step
    split <;> omega
  have a1 : step (72921593+114791256*q) = 109382390+172186884*q := by
    unfold step
    split <;> omega
  have a2 : step (109382390+172186884*q) = 54691195+86093442*q := by
    unfold step
    split <;> omega
  have a3 : step (54691195+86093442*q) = 82036793+129140163*q := by
    unfold step
    split <;> omega
  have b0 : step (42631167+67108864*q) = 63946751+100663296*q := by
    unfold step
    split <;> omega
  have b1 : step (63946751+100663296*q) = 95920127+150994944*q := by
    unfold step
    split <;> omega
  have b2 : step (95920127+150994944*q) = 143880191+226492416*q := by
    unfold step
    split <;> omega
  have b3 : step (143880191+226492416*q) = 215820287+339738624*q := by
    unfold step
    split <;> omega
  have b4 : step (215820287+339738624*q) = 323730431+509607936*q := by
    unfold step
    split <;> omega
  have b5 : step (323730431+509607936*q) = 485595647+764411904*q := by
    unfold step
    split <;> omega
  have b6 : step (485595647+764411904*q) = 728393471+1146617856*q := by
    unfold step
    split <;> omega
  have b7 : step (728393471+1146617856*q) = 1092590207+1719926784*q := by
    unfold step
    split <;> omega
  have b8 : step (1092590207+1719926784*q) = 1638885311+2579890176*q := by
    unfold step
    split <;> omega
  have b9 : step (1638885311+2579890176*q) = 2458327967+3869835264*q := by
    unfold step
    split <;> omega
  have b10 : step (2458327967+3869835264*q) = 3687491951+5804752896*q := by
    unfold step
    split <;> omega
  have b11 : step (3687491951+5804752896*q) = 5531237927+8707129344*q := by
    unfold step
    split <;> omega
  have b12 : step (5531237927+8707129344*q) = 8296856891+13060694016*q := by
    unfold step
    split <;> omega
  have b13 : step (8296856891+13060694016*q) = 12445285337+19591041024*q := by
    unfold step
    split <;> omega
  have b14 : step (12445285337+19591041024*q) = 18667928006+29386561536*q := by
    unfold step
    split <;> omega
  have b15 : step (18667928006+29386561536*q) = 9333964003+14693280768*q := by
    unfold step
    split <;> omega
  have b16 : step (9333964003+14693280768*q) = 14000946005+22039921152*q := by
    unfold step
    split <;> omega
  have b17 : step (14000946005+22039921152*q) = 21001419008+33059881728*q := by
    unfold step
    split <;> omega
  have b18 : step (21001419008+33059881728*q) = 10500709504+16529940864*q := by
    unfold step
    split <;> omega
  have b19 : step (10500709504+16529940864*q) = 5250354752+8264970432*q := by
    unfold step
    split <;> omega
  have b20 : step (5250354752+8264970432*q) = 2625177376+4132485216*q := by
    unfold step
    split <;> omega
  have b21 : step (2625177376+4132485216*q) = 1312588688+2066242608*q := by
    unfold step
    split <;> omega
  have b22 : step (1312588688+2066242608*q) = 656294344+1033121304*q := by
    unfold step
    split <;> omega
  have b23 : step (656294344+1033121304*q) = 328147172+516560652*q := by
    unfold step
    split <;> omega
  have b24 : step (328147172+516560652*q) = 164073586+258280326*q := by
    unfold step
    split <;> omega
  have b25 : step (164073586+258280326*q) = 82036793+129140163*q := by
    unfold step
    split <;> omega
  simp only [iter, a0, a1, a2, a3, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25]
  exact ⟨by omega, by omega, trivial, by omega⟩



#print axioms even_debt_norm
#print axioms odd_debt_norm
#print axioms tail_gate
#print axioms long_tail_gate
#print axioms runN_invariant
#print axioms chart_branch4_detour

end CollatzDetourChooser
