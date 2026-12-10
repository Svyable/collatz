import Collatz.Engine

/-!
# Cell 1 — Even-valuation exit: the second meeting identity (M2) and the recursion (R2)

Source: Svyable/postprint, research branch `research/collatz-g2-frontier-20261209`,
PR #12. Port pinned to Svyable/unsolved-math-lab PR #39, commit 7ed84a48d790e4f97cab3be4d9b4e64513090cd0.
The source's proof structure is preserved, but this port imports Collatz.Engine,
uses namespaced declarations, and verifies against this repo's Lean toolchain.
It certifies conditional identities, NOT uniform termination or Collatz.

This file certifies the new identities of the even-valuation exit, one level
below the bridge note at commit `723090fa`
(`research/collatz-one-halving-bridge-20261209.md`, §1–§2), building on the PP-0008
coalescence note at commit `6cce04ff`. It is self-contained (core Lean only, no
Mathlib, no import of the coordinator's in-progress `Coalescence.lean`) so it builds
standalone. Lean 4.36.0, exit 0, no admitted proof gaps; standard axioms only.

Conventions (matching the notes):
- `collatzT` is the shortcut map: `n / 2` for even `n`, `(3 * n + 1) / 2` for odd `n`.
- An **exit point** is `y = 2 ^ s * u' - 1` with `s ≥ 2`, `u'` odd, and
  `g' = v2 (3 ^ s * u' - 1) = 1` (climb `s`, then exactly one halving).
- Its **twin** is `m = (y - 1) / 2 = 2 ^ (s - 1) * u' - 1`.
- `g_m = v2 (3 ^ (s - 1) * u' - 1)` and `B = (3 ^ (s - 1) * u' - 1) / 2 ^ g_m`.

Main results:
- `twin_halving_ge_two`: `g' = 1` forces `g_m ≥ 2` (as `4 ∣ 3 ^ (s-1) * u' - 1`).
- `exists_witness_of_four_dvd`: from `4 ∣ X` extract `g_m ≥ 2`, `B` odd with
  `X = 2 ^ g_m * B`.
- `second_meeting` (M2): if `g_m` is odd, `T ^ (s+1+2k'+3) (y) = T (m')`
  with `k' = (g_m - 2) / 2` and `m' = 3 ^ (k' + 1) * B`.
- `recursion_step` (R2): if `g_m` is even, `T ^ (s+1+2k') (y) = 2 * m' + 1`,
  a new exit point with twin `m'`.

This proves the meeting identities. Whether `m' < n` (the smaller-origin scope) is a
separate, non-uniform numerical condition — see `EVEN-EXIT-SPEC.md` §4–§6. Nothing
here claims Collatz, a solved conjecture, or anything about Principia (blocked).
-/

namespace Collatz.Scaleup.P1

/-! ## Basic definitions -/

/-- The shortcut Collatz map. -/
def collatzT (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Iteration of a function on `Nat`, by recursion on the count. -/
def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => f (iter f k x)

theorem iter_zero (f : Nat → Nat) (x : Nat) : iter f 0 x = x := rfl

theorem iter_succ (f : Nat → Nat) (k x : Nat) :
    iter f (k + 1) x = f (iter f k x) := rfl

theorem iter_add (f : Nat → Nat) (m n x : Nat) :
    iter f (m + n) x = iter f m (iter f n x) := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
    have h1 : m + 1 + n = (m + n) + 1 := by omega
    rw [h1, iter_succ, ih, iter_succ]

/-- Peeling one iteration off the front instead of the back. -/
theorem iter_succ' (f : Nat → Nat) (n x : Nat) :
    iter f (n + 1) x = iter f n (f x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter_succ, ih, iter_succ]

/-! ## The shortcut map on even / odd inputs -/

theorem collatzT_of_even {n : Nat} (h : n % 2 = 0) : collatzT n = n / 2 := by
  unfold collatzT
  rw [ite_eq_left h]

theorem collatzT_of_odd {n : Nat} (h : n % 2 = 1) : collatzT n = (3 * n + 1) / 2 := by
  unfold collatzT
  rw [ite_eq_right (by omega)]

/-! ## Power helpers -/

theorem pow_succ_eq (a k : Nat) : a ^ (k + 1) = a * a ^ k := by
  rw [show k + 1 = k.succ from rfl, Nat.pow_succ]
  ac_rfl

theorem two_pow_add_three (E : Nat) : 2 ^ (E + 3) = 8 * 2 ^ E := by
  rw [Nat.pow_add, show (2 : Nat) ^ 3 = 8 from rfl]
  exact Nat.mul_comm _ _

theorem two_pow_add_two (E : Nat) : 2 ^ (E + 2) = 4 * 2 ^ E := by
  rw [Nat.pow_add, show (2 : Nat) ^ 2 = 4 from rfl]
  exact Nat.mul_comm _ _

theorem two_pow_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ_eq]; omega

theorem three_pow_pos (k : Nat) : 0 < 3 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ_eq]; omega

/-! ## Parity helpers -/

theorem odd_mul {a b : Nat} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    (a * b) % 2 = 1 := by
  rw [Nat.mul_mod, ha, hb]

theorem odd_pow_three (k : Nat) : (3 ^ k) % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ_eq]
    omega

/-! ## The climb: one odd step, and the full `s`-step run -/

theorem collatzT_climb_step {s v : Nat} (hs : 1 ≤ s) (hv : v % 2 = 1) :
    collatzT (2 ^ s * v - 1) = 2 ^ (s - 1) * (3 * v) - 1 := by
  have hvpos : 1 ≤ v := by omega
  have hpow : 2 ^ s = 2 * 2 ^ (s - 1) := by
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ_eq]
  have hprod : 2 ^ s * v = 2 * (2 ^ (s - 1) * v) := by
    rw [hpow]; ac_rfl
  have h3 : 2 ^ (s - 1) * (3 * v) = 3 * (2 ^ (s - 1) * v) := by ac_rfl
  have hodd : (2 ^ s * v - 1) % 2 = 1 := by
    have hev : (2 ^ s * v) % 2 = 0 := by
      rw [hpow, show (2 * 2 ^ (s - 1)) * v = 2 * (2 ^ (s - 1) * v) from by ac_rfl]
      omega
    have hpos : 0 < 2 ^ s * v := Nat.mul_pos (two_pow_pos s) (by omega)
    omega
  rw [collatzT_of_odd hodd]
  omega

theorem climb_iter {r u k : Nat} (hk : k ≤ r) (hu : u % 2 = 1) :
    iter collatzT k (2 ^ r * u - 1) = 2 ^ (r - k) * (3 ^ k * u) - 1 := by
  induction k with
  | zero =>
    show 2 ^ r * u - 1 = 2 ^ r * (3 ^ 0 * u) - 1
    rw [Nat.pow_zero, Nat.one_mul]
  | succ k ih =>
    have hk' : k ≤ r := by omega
    have hodd : (3 ^ k * u) % 2 = 1 := odd_mul (odd_pow_three k) hu
    rw [iter_succ, ih hk', collatzT_climb_step (by omega : 1 ≤ r - k) hodd]
    have hr : r - k - 1 = r - (k + 1) := by omega
    have h3 : 3 * (3 ^ k * u) = 3 ^ (k + 1) * u := by
      rw [pow_succ_eq]; ac_rfl
    rw [hr, h3]

/-! ## Halving a pure power of two times an odd part -/

theorem iter_halve {g B : Nat} : iter collatzT g (2 ^ g * B) = B := by
  induction g with
  | zero => simp [iter]
  | succ g ih =>
    rw [iter_succ']
    have h2 : 2 ^ (g + 1) * B = 2 * (2 ^ g * B) := by
      rw [pow_succ_eq]; ac_rfl
    rw [h2]
    have hev : (2 * (2 ^ g * B)) % 2 = 0 := by omega
    rw [collatzT_of_even hev]
    have hdiv : (2 * (2 ^ g * B)) / 2 = 2 ^ g * B := by omega
    rw [hdiv]
    exact ih

/-! ## Extracting the 2-adic witness from a positive integer -/

theorem exists_pow_two_mul_odd : ∀ X : Nat, 0 < X →
    ∃ g B, X = 2 ^ g * B ∧ B % 2 = 1 := by
  intro X
  induction X using Nat.strongRecOn with
  | _ X ih =>
    intro hX
    by_cases hodd : X % 2 = 1
    · exact ⟨0, X, by simp, hodd⟩
    · have hev : X % 2 = 0 := by omega
      obtain ⟨X', hX'⟩ : ∃ X', X = 2 * X' := ⟨X / 2, by omega⟩
      have hX'pos : 0 < X' := by omega
      have hX'lt : X' < X := by omega
      obtain ⟨g, B, hB, hBodd⟩ := ih X' hX'lt hX'pos
      refine ⟨g + 1, B, ?_, hBodd⟩
      rw [hX', hB, pow_succ_eq]
      ac_rfl

/-- From `4 ∣ X` (with `X > 0`), extract a witness with valuation at least 2. -/
theorem exists_witness_of_four_dvd {X : Nat} (hX : 0 < X) (h4 : 4 ∣ X) :
    ∃ gm B, 2 ≤ gm ∧ B % 2 = 1 ∧ X = 2 ^ gm * B := by
  obtain ⟨g, B, hB, hBodd⟩ := exists_pow_two_mul_odd X hX
  by_cases hg : 2 ≤ g
  · exact ⟨g, B, hg, hBodd, hB⟩
  · have hg01 : g = 0 ∨ g = 1 := by omega
    rcases hg01 with rfl | rfl
    · rw [hB] at h4
      have h0 : (2 : Nat) ^ 0 * B = B := by simp
      rw [h0] at h4
      obtain ⟨c, hc⟩ := h4
      omega
    · rw [hB] at h4
      have h1 : (2 : Nat) ^ 1 * B = 2 * B := by simp
      rw [h1] at h4
      obtain ⟨c, hc⟩ := h4
      omega

/-! ## Twin lemma: the exit forces the twin's halving count to be at least 2 -/

/-- If `3 ^ s * u' - 1 = 2 * z` with `z` odd (i.e. `g' = 1`), then
`4 ∣ 3 ^ (s - 1) * u' - 1` (i.e. `g_m ≥ 2`). -/
theorem twin_halving_ge_two {s u' z : Nat} (hs : 1 ≤ s) (hz : z % 2 = 1)
    (h : 3 ^ s * u' - 1 = 2 * z) :
    4 ∣ 3 ^ (s - 1) * u' - 1 := by
  have h3s : 3 ^ s * u' = 3 * (3 ^ (s - 1) * u') := by
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    rw [pow_succ_eq]
    ac_rfl
  -- 3 * (3^(s-1) * u') ≡ 3 (mod 4), hence 3^(s-1) * u' ≡ 1 (mod 4)
  have hmod : (3 ^ (s - 1) * u') % 4 = 1 := by omega
  exact ⟨(3 ^ (s - 1) * u' - 1) / 4, by omega⟩

/-! ## The (1,1)-block and the (4m+1)-meeting -/

/-- A block with exactly one odd step and one pure halving: `x ≡ 1 (mod 8)`. -/
theorem two_step_of_eight_dvd {D : Nat} (hD : 8 ∣ D) :
    iter collatzT 2 (1 + D) = 1 + 3 * D / 4 := by
  obtain ⟨c, rfl⟩ := hD
  have hodd : (1 + 8 * c) % 2 = 1 := by omega
  have hev : ((3 * (1 + 8 * c) + 1) / 2) % 2 = 0 := by omega
  show collatzT (collatzT (1 + 8 * c)) = 1 + 3 * (8 * c) / 4
  rw [collatzT_of_odd hodd, collatzT_of_even hev]
  omega

/-- The meeting at `4m+1`: three shortcut steps land on `T(m)`. -/
theorem meeting_of_four_mul_add_one {m : Nat} (hm : m % 2 = 1) :
    iter collatzT 3 (4 * m + 1) = collatzT m := by
  show collatzT (collatzT (collatzT (4 * m + 1))) = collatzT m
  have h1 : collatzT (4 * m + 1) = 6 * m + 2 := by
    rw [collatzT_of_odd (by omega : (4 * m + 1) % 2 = 1)]
    omega
  have h2 : collatzT (6 * m + 2) = 3 * m + 1 := by
    rw [collatzT_of_even (by omega : (6 * m + 2) % 2 = 0)]
    omega
  have h3 : collatzT (3 * m + 1) = (3 * m + 1) / 2 := by
    rw [collatzT_of_even (by omega : (3 * m + 1) % 2 = 0)]
  rw [h1, h2, h3, collatzT_of_odd hm]

/-! ## The (1,1)-chain from `z` -/

/-- The chain formula: while the 2-adic exponent stays `≥ 3`, each `(1,1)` block
divides the excess by four and multiplies the odd coefficient by three. -/
theorem chain_formula {gm B z : Nat} (hgm : 2 ≤ gm)
    (hz : z = 1 + 3 * 2 ^ (gm - 1) * B) :
    ∀ j, j ≤ (gm - 2) / 2 →
      iter collatzT (2 * j) z = 1 + 3 ^ (j + 1) * 2 ^ (gm - 1 - 2 * j) * B := by
  intro j
  induction j with
  | zero =>
    intro _
    show z = 1 + 3 ^ (0 + 1) * 2 ^ (gm - 1 - 2 * 0) * B
    rw [hz]
    rfl
  | succ j ih =>
    intro hj
    have hj' : j ≤ (gm - 2) / 2 := by omega
    have ihj := ih hj'
    -- the exponent at step j is at least 3, so the next (1,1) block is legal
    have hE : 3 ≤ gm - 1 - 2 * j := by omega
    have h8 : 8 ∣ 3 ^ (j + 1) * 2 ^ (gm - 1 - 2 * j) * B := by
      obtain ⟨E, hE'⟩ : ∃ E, gm - 1 - 2 * j = E + 3 :=
        ⟨gm - 1 - 2 * j - 3, by omega⟩
      rw [hE']
      refine ⟨3 ^ (j + 1) * 2 ^ E * B, ?_⟩
      rw [two_pow_add_three]
      ac_rfl
    have hstep : iter collatzT (2 * (j + 1)) z
        = iter collatzT 2 (iter collatzT (2 * j) z) := by
      have hsum : 2 * (j + 1) = 2 + 2 * j := by omega
      rw [hsum, iter_add]
    rw [hstep, ihj, two_step_of_eight_dvd h8]
    -- 3 * D / 4 with D = 3^(j+1) * 2^(gm-1-2j) * B equals the next chain term
    have hD4 : 3 * (3 ^ (j + 1) * 2 ^ (gm - 1 - 2 * j) * B) / 4
        = 3 ^ (j + 2) * 2 ^ (gm - 1 - 2 * (j + 1)) * B := by
      have hpow : 2 ^ (gm - 1 - 2 * j) = 4 * 2 ^ (gm - 1 - 2 * (j + 1)) := by
        obtain ⟨E, hE'⟩ : ∃ E, gm - 1 - 2 * j = E + 2 :=
          ⟨gm - 1 - 2 * j - 2, by omega⟩
        have hE2 : gm - 1 - 2 * (j + 1) = E := by omega
        rw [hE', hE2, two_pow_add_two]
      have h3 : 3 ^ (j + 2) = 3 * 3 ^ (j + 1) := pow_succ_eq 3 (j + 1)
      rw [hpow, h3]
      have hnum : 3 * (3 ^ (j + 1) * (4 * 2 ^ (gm - 1 - 2 * (j + 1))) * B)
          = (3 * 3 ^ (j + 1) * 2 ^ (gm - 1 - 2 * (j + 1)) * B) * 4 := by ac_rfl
      rw [hnum]
      have hW : (3 * 3 ^ (j + 1) * 2 ^ (gm - 1 - 2 * (j + 1)) * B * 4) / 4
          = 3 * 3 ^ (j + 1) * 2 ^ (gm - 1 - 2 * (j + 1)) * B := by omega
      exact hW
    rw [hD4]

/-- From the twin witness, recover the un-subtracted equation (needs `u' ≥ 1`). -/
theorem witness_pos {s u' gm B : Nat} (hu : 1 ≤ u')
    (hwit : 3 ^ (s - 1) * u' - 1 = 2 ^ gm * B) :
    3 ^ (s - 1) * u' = 2 ^ gm * B + 1 := by
  have hA : 0 < 3 ^ (s - 1) * u' := Nat.mul_pos (three_pow_pos _) hu
  omega

/-! ## The `z`-formula: the exit's next point in chain form -/

/-- From the twin witness, `z = (3 ^ s * u' - 1) / 2` satisfies
`z = 1 + 3 * 2 ^ (g_m - 1) * B`. -/
theorem z_formula {s u' gm B : Nat} (hs : 1 ≤ s) (hgm : 1 ≤ gm) (hu : 1 ≤ u')
    (hwit : 3 ^ (s - 1) * u' - 1 = 2 ^ gm * B) :
    (3 ^ s * u' - 1) / 2 = 1 + 3 * 2 ^ (gm - 1) * B := by
  have h3s : 3 ^ s * u' = 3 * (3 ^ (s - 1) * u') := by
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    rw [pow_succ_eq]
    ac_rfl
  have h2g : 2 ^ gm * B = 2 * (2 ^ (gm - 1) * B) := by
    obtain ⟨t, rfl⟩ : ∃ t, gm = t + 1 := ⟨gm - 1, by omega⟩
    rw [pow_succ_eq]
    ac_rfl
  have hX : 3 ^ (s - 1) * u' = 2 ^ gm * B + 1 := witness_pos hu hwit
  have hmain : (3 ^ s * u' - 1) / 2 = 1 + 3 * (2 ^ (gm - 1) * B) := by omega
  rw [show 3 * (2 ^ (gm - 1) * B) = 3 * 2 ^ (gm - 1) * B from by ac_rfl] at hmain
  exact hmain

/-! ## The second meeting identity (M2) and the recursion (R2) -/

/-- M2: at an exit point, if the twin valuation `g_m` is odd, the orbit meets
`T (m')` with `m' = 3 ^ (k' + 1) * B`, `k' = (g_m - 2) / 2`. -/
theorem second_meeting {s u' gm B : Nat}
    (hs : 2 ≤ s) (hu : u' % 2 = 1)
    (hgm : 3 ≤ gm) (hgm_odd : gm % 2 = 1) (hB : B % 2 = 1)
    (hwit : 3 ^ (s - 1) * u' - 1 = 2 ^ gm * B) :
    iter collatzT (s + 1 + 2 * ((gm - 2) / 2) + 3) (2 ^ s * u' - 1)
      = collatzT (3 ^ ((gm - 2) / 2 + 1) * B) := by
  have hm'odd : (3 ^ ((gm - 2) / 2 + 1) * B) % 2 = 1 :=
    odd_mul (odd_pow_three ((gm - 2) / 2 + 1)) hB
  -- Step 1: climb to 3^s * u' - 1, then one halving to z
  have hclimb := climb_iter (r := s) (u := u') (k := s) (by omega : s ≤ s) hu
  simp only [Nat.sub_self, Nat.pow_zero, Nat.one_mul] at hclimb
  have hpar : (3 ^ s * u' - 1) % 2 = 0 := by
    have h3s : 3 ^ s * u' = 3 * (3 ^ (s - 1) * u') := by
      obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
      rw [pow_succ_eq]
      ac_rfl
    have h2g : 2 ^ gm * B = 2 * (2 ^ (gm - 1) * B) := by
      obtain ⟨t, rfl⟩ : ∃ t, gm = t + 1 := ⟨gm - 1, by omega⟩
      rw [pow_succ_eq]
      ac_rfl
    have hX : 3 ^ (s - 1) * u' = 2 ^ gm * B + 1 := witness_pos (by omega : 1 ≤ u') hwit
    omega
  have hzval : iter collatzT (s + 1) (2 ^ s * u' - 1)
      = 1 + 3 * 2 ^ (gm - 1) * B := by
    rw [iter_succ, hclimb, collatzT_of_even hpar]
    exact z_formula (by omega : 1 ≤ s) (by omega : 1 ≤ gm) (by omega : 1 ≤ u') hwit
  -- Step 2: the chain to j = k'; gm odd gives end exponent 2
  have hexp : gm - 1 - 2 * ((gm - 2) / 2) = 2 := by omega
  have hchain := chain_formula (gm := gm) (B := B)
    (z := 1 + 3 * 2 ^ (gm - 1) * B) (by omega : 2 ≤ gm) rfl ((gm - 2) / 2)
    (by omega : (gm - 2) / 2 ≤ (gm - 2) / 2)
  rw [hexp] at hchain
  have hchain' : iter collatzT (2 * ((gm - 2) / 2)) (1 + 3 * 2 ^ (gm - 1) * B)
      = 4 * (3 ^ ((gm - 2) / 2 + 1) * B) + 1 := by
    rw [hchain]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [h22]
    ac_rfl
  -- Step 3: combine and meet
  have hsplit : s + 1 + 2 * ((gm - 2) / 2) + 3
      = 3 + (2 * ((gm - 2) / 2) + (s + 1)) := by omega
  rw [hsplit, iter_add, iter_add, hzval, hchain',
    meeting_of_four_mul_add_one hm'odd]

/-- R2: at an exit point, if the twin valuation `g_m` is even, the chain ends at
`2 * m' + 1`, a new exit point with twin `m'`. -/
theorem recursion_step {s u' gm B : Nat}
    (hs : 2 ≤ s) (hu : u' % 2 = 1)
    (hgm : 2 ≤ gm) (hgm_even : gm % 2 = 0) (_hB : B % 2 = 1)
    (hwit : 3 ^ (s - 1) * u' - 1 = 2 ^ gm * B) :
    iter collatzT (s + 1 + 2 * ((gm - 2) / 2)) (2 ^ s * u' - 1)
      = 2 * (3 ^ ((gm - 2) / 2 + 1) * B) + 1 := by
  have hclimb := climb_iter (r := s) (u := u') (k := s) (by omega : s ≤ s) hu
  simp only [Nat.sub_self, Nat.pow_zero, Nat.one_mul] at hclimb
  have hpar : (3 ^ s * u' - 1) % 2 = 0 := by
    have h3s : 3 ^ s * u' = 3 * (3 ^ (s - 1) * u') := by
      obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
      rw [pow_succ_eq]
      ac_rfl
    have h2g : 2 ^ gm * B = 2 * (2 ^ (gm - 1) * B) := by
      obtain ⟨t, rfl⟩ : ∃ t, gm = t + 1 := ⟨gm - 1, by omega⟩
      rw [pow_succ_eq]
      ac_rfl
    have hX : 3 ^ (s - 1) * u' = 2 ^ gm * B + 1 := witness_pos (by omega : 1 ≤ u') hwit
    omega
  have hzval : iter collatzT (s + 1) (2 ^ s * u' - 1)
      = 1 + 3 * 2 ^ (gm - 1) * B := by
    rw [iter_succ, hclimb, collatzT_of_even hpar]
    exact z_formula (by omega : 1 ≤ s) (by omega : 1 ≤ gm) (by omega : 1 ≤ u') hwit
  have hexp : gm - 1 - 2 * ((gm - 2) / 2) = 1 := by omega
  have hchain := chain_formula (gm := gm) (B := B)
    (z := 1 + 3 * 2 ^ (gm - 1) * B) (by omega : 2 ≤ gm) rfl ((gm - 2) / 2)
    (by omega : (gm - 2) / 2 ≤ (gm - 2) / 2)
  rw [hexp] at hchain
  have hchain' : iter collatzT (2 * ((gm - 2) / 2)) (1 + 3 * 2 ^ (gm - 1) * B)
      = 2 * (3 ^ ((gm - 2) / 2 + 1) * B) + 1 := by
    rw [hchain]
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    rw [h21]
    ac_rfl
  have hsplit : s + 1 + 2 * ((gm - 2) / 2)
      = 2 * ((gm - 2) / 2) + (s + 1) := by omega
  rw [hsplit, iter_add, hzval, hchain']

/-! ## Axiom audit -/

#print axioms second_meeting
#print axioms recursion_step
#print axioms twin_halving_ge_two
#print axioms exists_witness_of_four_dvd


/-! ## Exact adapter to this repository's canonical engine step -/

/-- The locally defined shortcut map is definitionally the repository's map.
This is a *real equation*, not an assumed equivalence or an external axiom. -/
theorem step_eq_engine (n : Nat) : collatzT n = collatzStep n := rfl

/-- Every finite number of steps agrees with the canonical engine. -/
theorem iter_eq_engine (k n : Nat) :
    iter collatzT k n = collatzStep^[k] n := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [iter_succ, ih, step_eq_engine, Function.iterate_succ_apply']

/-- The second-meeting theorem transported to the canonical engine's map.
The witness decomposition remains an *explicit hypothesis*; this theorem
does not assume that an F-iteration terminates or that the witness is smaller. -/
theorem second_meeting_engine {s up gm B : Nat}
    (hs : 2 ≤ s) (hu : up % 2 = 1)
    (hgm : 3 ≤ gm) (hgm_odd : gm % 2 = 1) (hB : B % 2 = 1)
    (hwit : 3 ^ (s - 1) * up - 1 = 2 ^ gm * B) :
    collatzStep^[s + 1 + 2 * ((gm - 2) / 2) + 3] (2 ^ s * up - 1)
      = collatzStep (3 ^ ((gm - 2) / 2 + 1) * B) := by
  calc
    _ = iter collatzT (s + 1 + 2 * ((gm - 2) / 2) + 3)
          (2 ^ s * up - 1) := (iter_eq_engine _ _).symm
    _ = collatzT (3 ^ ((gm - 2) / 2 + 1) * B) :=
      second_meeting hs hu hgm hgm_odd hB hwit
    _ = collatzStep (3 ^ ((gm - 2) / 2 + 1) * B) := step_eq_engine _

/-- A recursive exit identity using exactly the canonical shortcut map. -/
theorem recursion_step_engine {s up gm B : Nat}
    (hs : 2 ≤ s) (hu : up % 2 = 1)
    (hgm : 2 ≤ gm) (hgm_even : gm % 2 = 0) (hB : B % 2 = 1)
    (hwit : 3 ^ (s - 1) * up - 1 = 2 ^ gm * B) :
    collatzStep^[s + 1 + 2 * ((gm - 2) / 2)] (2 ^ s * up - 1)
      = 2 * (3 ^ ((gm - 2) / 2 + 1) * B) + 1 := by
  calc
    _ = iter collatzT (s + 1 + 2 * ((gm - 2) / 2)) (2 ^ s * up - 1) :=
      (iter_eq_engine _ _).symm
    _ = 2 * (3 ^ ((gm - 2) / 2 + 1) * B) + 1 :=
      recursion_step hs hu hgm hgm_even hB hwit

#print axioms step_eq_engine
#print axioms iter_eq_engine
#print axioms second_meeting_engine
#print axioms recursion_step_engine

end Collatz.Scaleup.P1
