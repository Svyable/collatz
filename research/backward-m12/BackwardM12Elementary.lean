/-! # Backward Method 12 — Six elementary Lean formalizations (Collatz)

Spec-first formalizations of the six elementary items from forwarded
research (B) (see `COLLATZ-214-PIN.md` §(B)), grounded in PR #36
(`research/coalescence-packets`, branch `research/coalescence-packets-20261210`).

**Grounding in PR #36 (do not duplicate).** PR #36 Lean-checks: the
unequal-clock progression T^4(5695+11664q) = T^13(3999+8192q) and the
supporting odd-budget inequalities (`CrossLength.lean`); integer shadow
bounds, slope payment, a two-halving family (`ClimbShadow.lean`); a whole
progression with minimum meeting depth exactly six (`AtlasDepth.lean`).
This file formalizes what is NOT in PR #36: the E_L cross-length envelope
and H(n) coalescence invariant + Collatz equivalence (priority 6), the
strengthened dominance theorem (priority 2), the v=110 contractive
progression certificate (priority 4), monotonicity of dominance under word
extension (priority 5), and the cross-length AP lifting theorem
(priority 3). The exact finite inverse padding cutoff (Euler-period
compression a < 2·3^{r-1}) is written-only in PR #36 and is NOT among the
six priorities; it is noted as future work below.

**Definitions.** The five coordinator definitions (inverse efficiency,
arithmetic admissibility, contractive certificate, residue shielding,
dominance covering) and the coalescence-chart definition are the definition
coordinator's; they are not re-defined here. The word machinery below
(parity words, B(w), Realizes, invVal) is the forwarded research's own
vocabulary, stated in this file so the six theorems are self-contained.
The v=110 certificate (priority 4) is proved in bare arithmetic form: it
IS a coalescence chart (x₀, d_x, y₀, d_y, a, b) = (4, 9, 3, 8, 0, 3),
but no chart definition is introduced here.

**Style.** Standalone core-Lean, no imports (not even `import Lean`), per
the PR #36 packet pattern — check with `lean -DwarningAsError=true` on
Lean 4.35.0-rc2. Local `stepN`/`iterN` are the same defining equations as
`Collatz.Engine.collatzStep` / `^[·]`; the Collatz-equivalence theorem in
priority 6 is stated for these local copies, and the port to
`Collatz.Engine` is a mechanical import swap. Nothing here is claimed
proved beyond what `#print axioms` reports for each theorem.
-/

namespace BackwardM12


/-- [DEF] Shortcut Collatz step on ℕ (same defining equation as
    `Collatz.Engine.collatzStep`; local copy so this file is standalone
    core-Lean, per the PR #36 packet pattern). -/
def stepN (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- [DEF] Iterate of `stepN` (same pattern as PR #36 `CrossLength.iter`). -/
def iterN : Nat → Nat → Nat
  | 0, n => n
  | k+1, n => iterN k (stepN n)

/-! ## Priority 4 — Contractive progression certificate v = 110

  Word v = 110 (|v| = 3, s(v) = 2, B(v) = 5), I_v(n) = (8n − 5)/9,
  integral when n ≡ 4 (mod 9). Theorem: n ≡ 4 (mod 9) ⟹ T³((8n−5)/9) = n.
  In progression form this is the coalescence chart identity
  T⁰(4 + 9t) = T³(3 + 8t) for all t ≥ 0 — the chart (x₀, d_x, y₀, d_y, a, b)
  = (4, 9, 3, 8, 0, 3), contracting since 0 < 3 < 4 and 0 < 8 ≤ 9.
  The chart *definition* is the definition coordinator's; this file proves
  only the bare arithmetic identity (no chart vocabulary is introduced).
  PR #36's cross-length packet cites this 8/9 construction but does not
  Lean-check it; this certificate is not in PR #36. -/

/-- [P4] Progression form of the v = 110 certificate: the chart identity
    T⁰(4 + 9t) = T³(3 + 8t). Steps: 3+8t odd → 5+12t odd → 8+18t even → 4+9t. -/
theorem contractive_110_progression (t : Nat) :
    iterN 3 (3 + 8 * t) = 4 + 9 * t := by
  have h0 : stepN (3 + 8 * t) = 5 + 12 * t := by
    unfold stepN; split <;> omega
  have h1 : stepN (5 + 12 * t) = 8 + 18 * t := by
    unfold stepN; split <;> omega
  have h2 : stepN (8 + 18 * t) = 4 + 9 * t := by
    unfold stepN; split <;> omega
  simp only [iterN, h0, h1, h2]

/-- [P4] The v = 110 certificate: n ≡ 4 (mod 9) ⟹ T³((8n−5)/9) = n.
    (Checked instances: n = 13, 31, 49 give m = 11, 27, 43.) -/
theorem contractive_110 (n : Nat) (h : n % 9 = 4) :
    iterN 3 ((8 * n - 5) / 9) = n := by
  obtain ⟨j, hj⟩ : ∃ j, n = 9 * j + 4 := ⟨n / 9, by omega⟩
  have hm : (8 * n - 5) / 9 = 3 + 8 * j := by omega
  rw [hm, contractive_110_progression]
  omega

/-- [P4 corollary] Every n ≡ 4 (mod 9) coalesces with a strictly smaller
    positive m (m = (8n−5)/9 < n, T³(m) = T⁰(n)): n is not a least
    nonterminating origin, in M0's `smallerOrbitCoalescence` sense. -/
theorem contractive_110_coalescence (n : Nat) (hn : 0 < n) (h : n % 9 = 4) :
    ∃ m : Nat, 0 < m ∧ m < n ∧ iterN 3 m = iterN 0 n := by
  obtain ⟨j, hj⟩ : ∃ j, n = 9 * j + 4 := ⟨n / 9, by omega⟩
  refine ⟨(8 * n - 5) / 9, by omega, by omega, ?_⟩
  rw [contractive_110 n h]
  rfl

#print axioms contractive_110_progression
#print axioms contractive_110
#print axioms contractive_110_coalescence


/-- [DEF] Shortcut Collatz step on ℤ (integer extension of `stepN`). -/
def tInt (n : Int) : Int := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- [DEF] Iterate of `tInt`. -/
def iterZ : Nat → Int → Int
  | 0, n => n
  | k+1, n => iterZ k (tInt n)

/-- [DEF] Odd-step count s(w) of a parity word (head = first step). -/
def oddCount : List Bool → Nat
  | [] => 0
  | true :: w => oddCount w + 1
  | false :: w => oddCount w

/-- [DEF] Affine offset B(w): T^k(n) = (3^s n + B(w)) / 2^k for n realizing w.
    Recursion (head-first): B([]) = 0, B(0::w) = 2B(w),
    B(1::w) = 3^s(w) + 2B(w). -/
def wordB : List Bool → Int
  | [] => 0
  | false :: w => 2 * wordB w
  | true :: w => (3 : Int) ^ oddCount w + 2 * wordB w

/-- [DEF] n realizes the parity word w: the parity of T^i(n) is w[i]. -/
def Realizes (w : List Bool) (n : Int) : Prop :=
  match w with
  | [] => True
  | false :: w' => n % 2 = 0 ∧ Realizes w' (tInt n)
  | true :: w' => n % 2 = 1 ∧ Realizes w' (tInt n)

/-- [DEF] Inverse value I_w(y) = (2^|w| y − B(w)) / 3^s(w) (integer division). -/
def invVal (w : List Bool) (y : Int) : Int :=
  ((2 : Int) ^ w.length * y - wordB w) / (3 : Int) ^ oddCount w

/-- `Int.pow` is defined by sign cases, so `pow_succ` is not definitional;
    route through `Int.pow_succ` / `Int.pow_zero`. -/
theorem pow_succ_int (a : Int) (n : Nat) : a ^ (n + 1) = a ^ n * a := by
  show a ^ n.succ = a ^ n * a
  exact Int.pow_succ a n
theorem pow_zero_int (a : Int) : a ^ 0 = 1 := Int.pow_zero a

theorem three_pow_pos (s : Nat) : (0 : Int) < (3 : Int) ^ s := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [pow_succ_int]
    exact Int.mul_pos ih (by decide)

theorem three_pow_mod_two (s : Nat) : (3 : Int) ^ s % 2 = 1 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [pow_succ_int]
    omega

theorem wordB_mod_two_false (w : List Bool) : wordB (false :: w) % 2 = 0 := by
  show (2 * wordB w) % 2 = 0
  omega

theorem wordB_mod_two_true (w : List Bool) : wordB (true :: w) % 2 = 1 := by
  show ((3 : Int) ^ oddCount w + 2 * wordB w) % 2 = 1
  have h3 := three_pow_mod_two (oddCount w)
  omega

theorem tInt_nonpos {n : Int} (h : n ≤ 0) : tInt n ≤ 0 := by
  unfold tInt
  split <;> omega

theorem tInt_pos {n : Int} (h : 0 < n) : 0 < tInt n := by
  unfold tInt
  split <;> omega

theorem iterZ_nonpos : ∀ (k : Nat) (n : Int), n ≤ 0 → iterZ k n ≤ 0 := by
  intro k
  induction k with
  | zero => intro n h; exact h
  | succ k ih => intro n h; exact ih (tInt n) (tInt_nonpos h)

theorem iterZ_pos : ∀ (k : Nat) (n : Int), 0 < n → 0 < iterZ k n := by
  intro k
  induction k with
  | zero => intro n h; exact h
  | succ k ih => intro n h; exact ih (tInt n) (tInt_pos h)

/-- [LEMMA] Affine identity: a realization's endpoint is affine in the start. -/
theorem affine_identity : ∀ (w : List Bool) (n : Int), Realizes w n →
    (2 : Int) ^ w.length * iterZ w.length n =
      (3 : Int) ^ oddCount w * n + wordB w := by
  intro w
  induction w with
  | nil =>
    intro n h
    simp only [List.length_nil, oddCount, wordB, iterZ, pow_zero_int]
    omega
  | cons b w ih =>
    intro n h
    cases b with
    | false =>
      obtain ⟨hpar, hr⟩ := h
      have ih' := ih (tInt n) hr
      have ht : tInt n = n / 2 := by unfold tInt; split <;> omega
      have hn2 : 2 * (n / 2) = n := by omega
      have key : (3 : Int) ^ oddCount w * n
          = 2 * ((3 : Int) ^ oddCount w * (n / 2)) := by
        have e : (3 : Int) ^ oddCount w * (2 * (n / 2))
            = 2 * ((3 : Int) ^ oddCount w * (n / 2)) := by ac_rfl
        rwa [hn2] at e
      have step2 : 2 * ((2 : Int) ^ w.length * iterZ w.length (tInt n))
          = 2 * ((3 : Int) ^ oddCount w * (n / 2) + wordB w) := by rw [ih', ht]
      simp only [List.length_cons, iterZ, wordB, oddCount, pow_succ_int]
      rw [show (2 : Int) ^ w.length * 2 * iterZ w.length (tInt n)
          = 2 * ((2 : Int) ^ w.length * iterZ w.length (tInt n)) from by ac_rfl]
      rw [step2]
      omega
    | true =>
      obtain ⟨hpar, hr⟩ := h
      have ih' := ih (tInt n) hr
      have ht : tInt n = (3 * n + 1) / 2 := by
        unfold tInt; split <;> omega
      have hn2 : 2 * ((3 * n + 1) / 2) = 3 * n + 1 := by omega
      have key : (3 : Int) ^ oddCount w * (3 * n + 1)
          = 2 * ((3 : Int) ^ oddCount w * ((3 * n + 1) / 2)) := by
        have e : (3 : Int) ^ oddCount w * (2 * ((3 * n + 1) / 2))
            = 2 * ((3 : Int) ^ oddCount w * ((3 * n + 1) / 2)) := by ac_rfl
        rwa [hn2] at e
      have key2 : (3 : Int) ^ oddCount w * 3 * n
          = 3 * ((3 : Int) ^ oddCount w * n) := by ac_rfl
      have key3 : (3 : Int) ^ oddCount w * (3 * n + 1)
          = 3 * ((3 : Int) ^ oddCount w * n) + (3 : Int) ^ oddCount w := by
        rw [Int.mul_add, Int.mul_one]
        ac_rfl
      have step2 : 2 * ((2 : Int) ^ w.length * iterZ w.length (tInt n))
          = 2 * ((3 : Int) ^ oddCount w * ((3 * n + 1) / 2) + wordB w) := by
        rw [ih', ht]
      simp only [List.length_cons, iterZ, wordB, oddCount, pow_succ_int]
      rw [show (2 : Int) ^ w.length * 2 * iterZ w.length (tInt n)
          = 2 * ((2 : Int) ^ w.length * iterZ w.length (tInt n)) from by ac_rfl]
      rw [step2]
      omega

#print axioms affine_identity
#print axioms iterZ_nonpos
#print axioms iterZ_pos

/-! ## Priority 1 — Integral inverse ⟹ positive realizability

If I_w(y) is integral and y > 0, then m := I_w(y) is a positive integer
that realizes w with T^|w|(m) = y. Positivity is not from size: it is from
the integer extension of T, which keeps nonpositive integers nonpositive
(`iterZ_nonpos`), so a realization with positive endpoint must start
positive. The induction peels the word from the front: the parity of m is
forced by the key equation mod 2, and tInt m is the inverse value for the
tail word, to which the induction hypothesis applies. -/

/-- [P1] Integral inverse ⟹ positive realizability. -/
theorem integral_inverse_realizes : ∀ (w : List Bool) (y : Int), 0 < y →
    (3 : Int) ^ oddCount w ∣ (2 : Int) ^ w.length * y - wordB w →
    0 < invVal w y ∧ Realizes w (invVal w y) ∧ iterZ w.length (invVal w y) = y := by
  intro w
  induction w with
  | nil =>
    intro y hy hint
    refine ⟨?_, True.intro, ?_⟩
    · show 0 < (((2 : Int) ^ [].length * y - wordB []) / (3 : Int) ^ oddCount [])
      simp only [List.length_nil, oddCount, wordB, pow_zero_int]
      omega
    · simp only [List.length_nil, iterZ]
      unfold invVal
      simp only [List.length_nil, oddCount, wordB, pow_zero_int]
      omega
  | cons b w ih =>
    intro y hy hint
    obtain ⟨m, hm⟩ : ∃ m : Int, m = invVal (b :: w) y := ⟨_, rfl⟩
    rw [← hm]
    have hmul : (3 : Int) ^ oddCount (b :: w) * m
        = (2 : Int) ^ (b :: w).length * y - wordB (b :: w) := by
      rw [hm]
      unfold invVal
      exact Int.mul_ediv_cancel' hint
    cases b with
    | false =>
      have hmul' : (3 : Int) ^ oddCount w * m
          = (2 : Int) ^ (w.length + 1) * y - 2 * wordB w := hmul
      have e2y : (2 : Int) ^ (w.length + 1) * y = 2 * ((2 : Int) ^ w.length * y) := by
        rw [pow_succ_int]; ac_rfl
      have hpar : m % 2 = 0 := by
        have h3 := three_pow_mod_two (oddCount w)
        have hmod : ((3 : Int) ^ oddCount w * m) % 2 = 0 := by
          rw [hmul', e2y]
          omega
        rw [Int.mul_emod, h3] at hmod
        omega
      have hm2 : m = 2 * (m / 2) := by omega
      have key : (3 : Int) ^ oddCount w * (m / 2)
          = (2 : Int) ^ w.length * y - wordB w := by
        have e1 : (3 : Int) ^ oddCount w * m
            = 2 * ((3 : Int) ^ oddCount w * (m / 2)) := by
          have e : (3 : Int) ^ oddCount w * (2 * (m / 2))
              = 2 * ((3 : Int) ^ oddCount w * (m / 2)) := by ac_rfl
          rwa [← hm2] at e
        rw [e2y] at hmul'
        omega
      have htm : tInt m = invVal w y := by
        have hstep : tInt m = m / 2 := by unfold tInt; split <;> omega
        rw [hstep]
        unfold invVal
        rw [← key]
        exact (Int.mul_ediv_cancel_left _ (by have := three_pow_pos (oddCount w); omega)).symm
      have hint' : (3 : Int) ^ oddCount w ∣ (2 : Int) ^ w.length * y - wordB w :=
        ⟨m / 2, key.symm⟩
      have ih' := ih y hy hint'
      have hreal : Realizes (false :: w) m := ⟨hpar, by rw [htm]; exact ih'.2.1⟩
      have hiter : iterZ (false :: w).length m = y := by
        show iterZ w.length (tInt m) = y
        rw [htm]
        exact ih'.2.2
      have hpos : 0 < m := by
        rcases Classical.em (0 < m) with hlt | hcon
        · exact hlt
        · have hle : m ≤ 0 := by omega
          have hle2 := iterZ_nonpos (false :: w).length m hle
          rw [hiter] at hle2
          omega
      exact ⟨hpos, hreal, hiter⟩
    | true =>
      have hmul' : (3 : Int) ^ (oddCount w + 1) * m
          = (2 : Int) ^ (w.length + 1) * y
            - ((3 : Int) ^ oddCount w + 2 * wordB w) := hmul
      have h3s : (3 : Int) ^ (oddCount w + 1) = 3 * (3 : Int) ^ oddCount w := by
        rw [pow_succ_int]; ac_rfl
      have e2y : (2 : Int) ^ (w.length + 1) * y = 2 * ((2 : Int) ^ w.length * y) := by
        rw [pow_succ_int]; ac_rfl
      have hpar : m % 2 = 1 := by
        have h3 := three_pow_mod_two (oddCount w)
        have hmod : ((3 : Int) ^ (oddCount w + 1) * m) % 2 = 1 := by
          rw [hmul', e2y]
          omega
        have hV : ((3 : Int) * (3 : Int) ^ oddCount w) % 2 = 1 := by omega
        rw [Int.mul_emod, h3s, hV] at hmod
        omega
      have hm2 : 2 * ((3 * m + 1) / 2) = 3 * m + 1 := by omega
      have key : (3 : Int) ^ oddCount w * ((3 * m + 1) / 2)
          = (2 : Int) ^ w.length * y - wordB w := by
        have e2 : (3 : Int) ^ oddCount w * (3 * m + 1)
            = (3 : Int) ^ (oddCount w + 1) * m + (3 : Int) ^ oddCount w := by
          rw [Int.mul_add, Int.mul_one, h3s]
          ac_rfl
        have e3 : (3 : Int) ^ oddCount w * (3 * m + 1)
            = 2 * ((3 : Int) ^ oddCount w * ((3 * m + 1) / 2)) := by
          have e : (3 : Int) ^ oddCount w * (2 * ((3 * m + 1) / 2))
              = 2 * ((3 : Int) ^ oddCount w * ((3 * m + 1) / 2)) := by ac_rfl
          rwa [hm2] at e
        rw [e2y] at hmul'
        omega
      have htm : tInt m = invVal w y := by
        have hstep : tInt m = (3 * m + 1) / 2 := by unfold tInt; split <;> omega
        rw [hstep]
        unfold invVal
        rw [← key]
        exact (Int.mul_ediv_cancel_left _ (by have := three_pow_pos (oddCount w); omega)).symm
      have hint' : (3 : Int) ^ oddCount w ∣ (2 : Int) ^ w.length * y - wordB w :=
        ⟨(3 * m + 1) / 2, key.symm⟩
      have ih' := ih y hy hint'
      have hreal : Realizes (true :: w) m := ⟨hpar, by rw [htm]; exact ih'.2.1⟩
      have hiter : iterZ (true :: w).length m = y := by
        show iterZ w.length (tInt m) = y
        rw [htm]
        exact ih'.2.2
      have hpos : 0 < m := by
        rcases Classical.em (0 < m) with hlt | hcon
        · exact hlt
        · have hle : m ≤ 0 := by omega
          have hle2 := iterZ_nonpos (true :: w).length m hle
          rw [hiter] at hle2
          omega
      exact ⟨hpos, hreal, hiter⟩

#print axioms integral_inverse_realizes

/-! ## Priority 2 — Strengthened dominance

The original dominance theorem requires 0 < Δ(w) < n. Positivity of the
smaller witness is automatic: m = n − Δ(w) realizes the extremal word
with T^k(m) = T^k(n) > 0, so m must be positive (P1 + `iterZ_nonpos`).
Strengthened: Δ(w) > 0 ⟹ 0 < m < n for every positive integer realizing w
— an entire proof obligation removed. Here Δ is the pair form
Δ(w, w') = (B(w') − B(w)) / 3^s, with w' the dominating (extremal) word:
same length, same odd count, B(w') ≡ B(w) (mod 3^s), B(w') > B(w).
The single-word Δ(w) with the canonical B-maximal word in the congruence
class is future work, pending the coordinator's dominance-covering
definition; the pair form is the exact content of the forwarded theorem. -/

/-- [DEF] Dominance (forwarded research (B)): w' dominates w. -/
def Dominates (w' w : List Bool) : Prop :=
  w'.length = w.length ∧ oddCount w' = oddCount w ∧
    (3 : Int) ^ oddCount w ∣ wordB w' - wordB w ∧ wordB w < wordB w'

/-- [P2] Strengthened dominance: Δ > 0 ⟹ 0 < m < n, m realizing w' with
    the same endpoint. -/
theorem strengthened_dominance {w w' : List Bool} (h : Dominates w' w)
    {n : Int} (hn : 0 < n) (hr : Realizes w n) :
    ∃ m : Int, 0 < m ∧ m < n ∧ Realizes w' m ∧
      iterZ w.length m = iterZ w.length n := by
  obtain ⟨hlen, hs, hdvd, hlt⟩ := h
  obtain ⟨d, hd⟩ := hdvd
  have h3pos : (0 : Int) < (3 : Int) ^ oddCount w := three_pow_pos _
  have h3pos' : (0 : Int) < (3 : Int) ^ oddCount w' := by rw [hs]; exact h3pos
  have hdpos : 0 < d := by
    have hpos' : (0 : Int) < (3 : Int) ^ oddCount w * d := by
      rw [← hd]; omega
    rcases Classical.em (0 < d) with hlt | hcon
    · exact hlt
    · have hle : d ≤ 0 := by omega
      have h1 : (0 : Int) ≤ (3 : Int) ^ oddCount w * (-d) :=
        Int.mul_nonneg (by omega) (by omega)
      have h2 : (3 : Int) ^ oddCount w * d + (3 : Int) ^ oddCount w * (-d) = 0 := by
        have hz : d + -d = 0 := by omega
        rw [← Int.mul_add, hz]
        omega
      omega
  have haff := affine_identity w n hr
  have hmul : (3 : Int) ^ oddCount w' * (n - d)
      = (2 : Int) ^ w'.length * iterZ w.length n - wordB w' := by
    rw [hs, hlen, Int.mul_sub]
    omega
  have hint' : (3 : Int) ^ oddCount w'
      ∣ (2 : Int) ^ w'.length * iterZ w.length n - wordB w' :=
    ⟨n - d, hmul.symm⟩
  have hy : 0 < iterZ w.length n := iterZ_pos _ _ hn
  have p1 := integral_inverse_realizes w' (iterZ w.length n) hy hint'
  have hval : invVal w' (iterZ w.length n) = n - d := by
    unfold invVal
    rw [← hmul]
    exact Int.mul_ediv_cancel_left _
      (by have := h3pos'; omega)
  refine ⟨n - d, ?_, ?_, ?_, ?_⟩
  · rw [← hval]; exact p1.1
  · omega
  · rw [← hval]; exact p1.2.1
  · have hiter := p1.2.2
    rw [hlen] at hiter
    rw [← hval]
    exact hiter

#print axioms strengthened_dominance

/-! ## Priority 5 — Monotonicity of dominance under word extension

Dominance is preserved by appending a step at the end of the word:
B(w++[0]) = B(w), B(w++[1]) = 3B(w) + 2^|w|, s(w++[b]) = s(w) + b, so
both the congruence B(w') ≡ B(w) (mod 3^s) and the strict inequality
B(w') > B(w) survive extension (with Δ ↦ Δ for b = 0 and Δ ↦ 3Δ for
b = 1). "Extension" here means appending at the end of the trajectory;
prepending a step at the start is a different statement and is not claimed. -/

theorem oddCount_append_false (w : List Bool) :
    oddCount (w ++ [false]) = oddCount w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    cases c with
    | false => simp only [List.cons_append, oddCount, ih]
    | true => simp only [List.cons_append, oddCount, ih]

theorem oddCount_append_true (w : List Bool) :
    oddCount (w ++ [true]) = oddCount w + 1 := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    cases c with
    | false => simp only [List.cons_append, oddCount, ih]
    | true => simp only [List.cons_append, oddCount, ih]

theorem wordB_append_false (w : List Bool) : wordB (w ++ [false]) = wordB w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    cases c with
    | false => simp only [List.cons_append, wordB, ih]
    | true => simp only [List.cons_append, wordB, oddCount_append_false, ih]

theorem wordB_append_true (w : List Bool) :
    wordB (w ++ [true]) = 3 * wordB w + (2 : Int) ^ w.length := by
  induction w with
  | nil =>
    show (3 : Int) ^ oddCount [] + 2 * wordB [] = 3 * wordB [] + (2 : Int) ^ [].length
    simp only [oddCount, wordB, List.length_nil, pow_zero_int]
    omega
  | cons c w ih =>
    cases c with
    | false =>
      have h2 : (2 : Int) ^ (w.length + 1) = 2 ^ w.length * 2 := pow_succ_int 2 _
      simp only [List.cons_append, wordB, ih, List.length_cons, h2]
      omega
    | true =>
      have hs : oddCount (w ++ [true]) = oddCount w + 1 := oddCount_append_true w
      have h2 : (2 : Int) ^ (w.length + 1) = 2 ^ w.length * 2 := pow_succ_int 2 _
      have h3 : (3 : Int) ^ (oddCount w + 1) = 3 * (3 : Int) ^ oddCount w := by
        rw [pow_succ_int]; ac_rfl
      simp only [List.cons_append, wordB, hs, ih, List.length_cons, h2, h3]
      omega

/-- [P5] Dominance is monotone under word extension (appending a step). -/
theorem dominance_extends {w w' : List Bool} (h : Dominates w' w) (b : Bool) :
    Dominates (w' ++ [b]) (w ++ [b]) := by
  obtain ⟨hlen, hs, hdvd, hlt⟩ := h
  cases b with
  | false =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, hlen]
    · rw [oddCount_append_false, oddCount_append_false, hs]
    · rw [oddCount_append_false]
      simpa only [wordB_append_false] using hdvd
    · simpa only [wordB_append_false] using hlt
  | true =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, hlen]
    · rw [oddCount_append_true, oddCount_append_true, hs]
    · obtain ⟨d, hd⟩ := hdvd
      refine ⟨d, ?_⟩
      rw [oddCount_append_true, wordB_append_true, wordB_append_true, hlen,
        pow_succ_int,
        show (3 : Int) ^ oddCount w * 3 * d = 3 * ((3 : Int) ^ oddCount w * d)
          from by ac_rfl]
      omega
    · rw [wordB_append_true, wordB_append_true, hlen]
      omega

#print axioms dominance_extends

/-! ## Priority 3 — Cross-length residue lifting (AP lifting theorem)

Word w (length k, odd count s) realized by n₀ with endpoint y₀, versus a
competing inverse word v (length ℓ, odd count t). Realizations of w form
the progression n₀ + 2^k·q with endpoints y₀ + 3^s·q; the integrality of
I_v(y₀ + 3^s·q) is a linear congruence in q; the signed difference
D(q) = I_v(y(q)) − n(q) satisfies 3^t·D(q) = A·q + C with
A = 2^ℓ·3^s − 2^k·3^t and C = 2^ℓ·y₀ − B(v) − 3^t·n₀, giving the three
regimes: contractive A < 0 (ρ < 1, competitor eventually smaller and stays
smaller), balanced A = 0 (ρ = 1, constant difference — recovers same-length
same-count dominance), expansive A > 0 (ρ > 1, finitely many initial values
only). -/

theorem pow_add_int (a : Int) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero =>
    rw [Nat.add_zero, pow_zero_int]
    omega
  | succ n ih =>
    have e1 : a ^ (m + (n + 1)) = a ^ (m + n) * a := by
      rw [show m + (n + 1) = (m + n) + 1 from by omega, pow_succ_int]
    rw [e1, ih, pow_succ_int]
    ac_rfl

theorem two_pow_mod_three (ℓ : Nat) :
    (2 : Int) ^ ℓ % 3 = 1 ∨ (2 : Int) ^ ℓ % 3 = 2 := by
  induction ℓ with
  | zero => exact Or.inl (by decide)
  | succ ℓ ih =>
    rw [pow_succ_int]
    rcases ih with h | h <;> omega

theorem three_dvd_of_dvd_mul_two_pow {ℓ : Nat} {d : Int}
    (h : (3 : Int) ∣ (2 : Int) ^ ℓ * d) : (3 : Int) ∣ d := by
  have h0 : ((2 : Int) ^ ℓ * d) % 3 = 0 := Int.emod_eq_zero_of_dvd h
  rw [Int.mul_emod] at h0
  rcases two_pow_mod_three ℓ with h2 | h2 <;> rw [h2] at h0
  · have hd : d % 3 = 0 := by omega
    exact Int.dvd_of_emod_eq_zero hd
  · have hd : d % 3 = 0 := by omega
    exact Int.dvd_of_emod_eq_zero hd

theorem three_pow_dvd_of_dvd_mul_two_pow {m ℓ : Nat} {d : Int}
    (h : (3 : Int) ^ m ∣ (2 : Int) ^ ℓ * d) : (3 : Int) ^ m ∣ d := by
  induction m with
  | zero =>
    refine ⟨d, ?_⟩
    rw [pow_zero_int]
    omega
  | succ m ih =>
    have hdiv : (3 : Int) ^ m ∣ (2 : Int) ^ ℓ * d := by
      obtain ⟨c, hc⟩ := h
      refine ⟨3 * c, ?_⟩
      rw [hc, pow_succ_int]
      ac_rfl
    have hd3 := ih hdiv
    obtain ⟨d', hd'⟩ := hd3
    have h3 : (3 : Int) ∣ (2 : Int) ^ ℓ * d' := by
      have e : (2 : Int) ^ ℓ * d = (3 : Int) ^ m * ((2 : Int) ^ ℓ * d') := by
        rw [hd']; ac_rfl
      have h3m : (3 : Int) ^ m ≠ 0 := by have := three_pow_pos m; omega
      rw [pow_succ_int, e] at h
      exact (Int.mul_dvd_mul_iff_left h3m).mp h
    have hd'3 := three_dvd_of_dvd_mul_two_pow h3
    obtain ⟨d'', hd''⟩ := hd'3
    refine ⟨d'', ?_⟩
    rw [hd', hd'', pow_succ_int]
    ac_rfl

/-- [P3a] Realizations of w form an arithmetic progression; endpoints shift
    by 3^s per step of 2^k. -/
theorem realizes_add_pow : ∀ (w : List Bool) (n : Int) (q : Int), Realizes w n →
    Realizes w (n + (2 : Int) ^ w.length * q) ∧
    iterZ w.length (n + (2 : Int) ^ w.length * q)
      = iterZ w.length n + (3 : Int) ^ oddCount w * q := by
  intro w
  induction w with
  | nil =>
    intro n q h
    refine ⟨True.intro, ?_⟩
    show n + (2 : Int) ^ [].length * q = n + (3 : Int) ^ oddCount [] * q
    simp only [List.length_nil, oddCount, pow_zero_int, Int.one_mul]
  | cons b w ih =>
    intro n q h
    cases b with
    | false =>
      obtain ⟨hpar, hr⟩ := h
      have h2 : (2 : Int) ^ (w.length + 1) = 2 ^ w.length * 2 := pow_succ_int 2 _
      have hpar2 : (n + (2 : Int) ^ (w.length + 1) * q) % 2 = 0 := by
        rw [h2, show (2 : Int) ^ w.length * 2 * q
          = 2 * ((2 : Int) ^ w.length * q) from by ac_rfl]
        omega
      have ht : tInt (n + (2 : Int) ^ (w.length + 1) * q)
          = tInt n + (2 : Int) ^ w.length * q := by
        have e : n + (2 : Int) ^ (w.length + 1) * q
            = n + 2 * ((2 : Int) ^ w.length * q) := by
          rw [h2]; ac_rfl
        rw [e]
        have hpar2' : (n + 2 * ((2 : Int) ^ w.length * q)) % 2 = 0 := by
          rw [← e]; exact hpar2
        unfold tInt
        split <;> omega
      have ih' := ih (tInt n) q hr
      refine ⟨?_, ?_⟩
      · show (n + (2 : Int) ^ (w.length + 1) * q) % 2 = 0
          ∧ Realizes w (tInt (n + (2 : Int) ^ (w.length + 1) * q))
        exact ⟨hpar2, by rw [ht]; exact ih'.1⟩
      · show iterZ w.length (tInt (n + (2 : Int) ^ (w.length + 1) * q))
          = iterZ w.length (tInt n) + (3 : Int) ^ oddCount w * q
        rw [ht]
        exact ih'.2
    | true =>
      obtain ⟨hpar, hr⟩ := h
      have h2 : (2 : Int) ^ (w.length + 1) = 2 ^ w.length * 2 := pow_succ_int 2 _
      have hpar2 : (n + (2 : Int) ^ (w.length + 1) * q) % 2 = 1 := by
        rw [h2, show (2 : Int) ^ w.length * 2 * q
          = 2 * ((2 : Int) ^ w.length * q) from by ac_rfl]
        omega
      have ht : tInt (n + (2 : Int) ^ (w.length + 1) * q)
          = tInt n + (2 : Int) ^ w.length * (3 * q) := by
        have e : n + (2 : Int) ^ (w.length + 1) * q
            = n + 2 * ((2 : Int) ^ w.length * q) := by
          rw [h2]; ac_rfl
        rw [e]
        have hpar2' : (n + 2 * ((2 : Int) ^ w.length * q)) % 2 = 1 := by
          rw [← e]; exact hpar2
        have e3 : (2 : Int) ^ w.length * (3 * q)
            = 3 * ((2 : Int) ^ w.length * q) := by ac_rfl
        rw [e3]
        unfold tInt
        split <;> omega
      have ih' := ih (tInt n) (3 * q) hr
      refine ⟨?_, ?_⟩
      · show (n + (2 : Int) ^ (w.length + 1) * q) % 2 = 1
          ∧ Realizes w (tInt (n + (2 : Int) ^ (w.length + 1) * q))
        exact ⟨hpar2, by rw [ht]; exact ih'.1⟩
      · show iterZ w.length (tInt (n + (2 : Int) ^ (w.length + 1) * q))
          = iterZ w.length (tInt n) + (3 : Int) ^ (oddCount w + 1) * q
        rw [ht, ih'.2, pow_succ_int]
        ac_rfl

/-- [P3b] Integrality of the competing inverse as a linear congruence in q. -/
theorem ap_integrality {w v : List Bool} {y₀ : Int} (q : Int) :
    (3 : Int) ^ oddCount v
        ∣ (2 : Int) ^ v.length * (y₀ + (3 : Int) ^ oddCount w * q) - wordB v ↔
      (3 : Int) ^ oddCount v
        ∣ (2 : Int) ^ v.length * y₀ - wordB v
          + (2 : Int) ^ v.length * (3 : Int) ^ oddCount w * q := by
  have e : (2 : Int) ^ v.length * (y₀ + (3 : Int) ^ oddCount w * q) - wordB v
      = ((2 : Int) ^ v.length * y₀ - wordB v)
        + (2 : Int) ^ v.length * (3 : Int) ^ oddCount w * q := by
    rw [Int.mul_add,
      show (2 : Int) ^ v.length * ((3 : Int) ^ oddCount w * q)
        = (2 : Int) ^ v.length * (3 : Int) ^ oddCount w * q from by ac_rfl]
    omega
  rw [e]

/-- [P3c] The integrality congruence determines q: q-independent when
    t ≤ s; a single residue class mod 3^(t−s) when t > s (if solvable). -/
theorem ap_integrality_cases {w v : List Bool} {y₀ : Int} :
    (oddCount v ≤ oddCount w →
      ∀ q : Int,
        ((3 : Int) ^ oddCount v
            ∣ (2 : Int) ^ v.length * (y₀ + (3 : Int) ^ oddCount w * q) - wordB v)
          ↔ (3 : Int) ^ oddCount v ∣ (2 : Int) ^ v.length * y₀ - wordB v)
    ∧ (oddCount w < oddCount v →
        (¬ ∃ q : Int,
            (3 : Int) ^ oddCount v
              ∣ (2 : Int) ^ v.length * (y₀ + (3 : Int) ^ oddCount w * q) - wordB v)
        ∨ (∃ q₀ : Int, ∀ q : Int,
            ((3 : Int) ^ oddCount v
                ∣ (2 : Int) ^ v.length * (y₀ + (3 : Int) ^ oddCount w * q) - wordB v)
              ↔ (3 : Int) ^ (oddCount v - oddCount w) ∣ q - q₀)) := by
  constructor
  · intro hle q
    rw [ap_integrality]
    have e : (3 : Int) ^ oddCount w
        = (3 : Int) ^ oddCount v * (3 : Int) ^ (oddCount w - oddCount v) := by
      rw [← pow_add_int]
      congr 1
      omega
    have hdvd : (3 : Int) ^ oddCount v
        ∣ (2 : Int) ^ v.length * (3 : Int) ^ oddCount w * q := by
      rw [e]
      refine ⟨(2 : Int) ^ v.length * (3 : Int) ^ (oddCount w - oddCount v) * q, ?_⟩
      ac_rfl
    constructor
    · intro h
      obtain ⟨c1, hc1⟩ := h
      obtain ⟨c2, hc2⟩ := hdvd
      have e2 : (3 : Int) ^ oddCount v * (c1 - c2)
          = (3 : Int) ^ oddCount v * c1 - (3 : Int) ^ oddCount v * c2 :=
        Int.mul_sub _ _ _
      exact ⟨c1 - c2, by omega⟩
    · intro h
      obtain ⟨c1, hc1⟩ := h
      obtain ⟨c2, hc2⟩ := hdvd
      have e2 : (3 : Int) ^ oddCount v * (c1 + c2)
          = (3 : Int) ^ oddCount v * c1 + (3 : Int) ^ oddCount v * c2 :=
        Int.mul_add _ _ _
      exact ⟨c1 + c2, by omega⟩
  · intro hlt
    rcases Classical.em (∃ q : Int,
        (3 : Int) ^ oddCount v
          ∣ (2 : Int) ^ v.length * (y₀ + (3 : Int) ^ oddCount w * q) - wordB v)
      with hex | hex
    · obtain ⟨q₁, hq₁⟩ := hex
      refine Or.inr ⟨q₁, ?_⟩
      intro q
      rw [ap_integrality q₁] at hq₁
      rw [ap_integrality q]
      have hst : (3 : Int) ^ oddCount v
          = (3 : Int) ^ oddCount w * (3 : Int) ^ (oddCount v - oddCount w) := by
        rw [← pow_add_int]
        congr 1
        omega
      have h3s_dvd : (3 : Int) ^ oddCount w
          ∣ (2 : Int) ^ v.length * y₀ - wordB v := by
        have h2 : (3 : Int) ^ oddCount w ∣ (3 : Int) ^ oddCount v :=
          ⟨(3 : Int) ^ (oddCount v - oddCount w), hst⟩
        have h3 : (3 : Int) ^ oddCount w
            ∣ (2 : Int) ^ v.length * y₀ - wordB v
              + (2 : Int) ^ v.length * (3 : Int) ^ oddCount w * q₁ := by
          obtain ⟨c, hc⟩ := hq₁
          obtain ⟨c', hc'⟩ := h2
          exact ⟨c * c', by rw [hc, hc']; ac_rfl⟩
        have h4 : (3 : Int) ^ oddCount w
            ∣ (2 : Int) ^ v.length * (3 : Int) ^ oddCount w * q₁ :=
          ⟨(2 : Int) ^ v.length * q₁, by ac_rfl⟩
        obtain ⟨c1, hc1⟩ := h3
        obtain ⟨c2, hc2⟩ := h4
        have e : (3 : Int) ^ oddCount w * (c1 - c2)
            = (3 : Int) ^ oddCount w * c1 - (3 : Int) ^ oddCount w * c2 :=
          Int.mul_sub _ _ _
        exact ⟨c1 - c2, by omega⟩
      obtain ⟨d, hd⟩ := h3s_dvd
      have key : ∀ q : Int,
          ((3 : Int) ^ oddCount v
              ∣ (2 : Int) ^ v.length * y₀ - wordB v
                + (2 : Int) ^ v.length * (3 : Int) ^ oddCount w * q)
            ↔ (3 : Int) ^ (oddCount v - oddCount w)
              ∣ d + (2 : Int) ^ v.length * q := by
        intro q
        have e1 : (2 : Int) ^ v.length * y₀ - wordB v
              + (2 : Int) ^ v.length * (3 : Int) ^ oddCount w * q
            = (3 : Int) ^ oddCount w * (d + (2 : Int) ^ v.length * q) := by
          rw [hd, Int.mul_add,
            show (2 : Int) ^ v.length * (3 : Int) ^ oddCount w * q
              = (3 : Int) ^ oddCount w * ((2 : Int) ^ v.length * q) from by ac_rfl]
        have h3m : (3 : Int) ^ oddCount w ≠ 0 := by have := three_pow_pos (oddCount w); omega
        constructor
        · intro h
          rw [e1, hst] at h
          exact (Int.mul_dvd_mul_iff_left h3m).mp h
        · intro h
          rw [e1, hst]
          exact (Int.mul_dvd_mul_iff_left h3m).mpr h
      constructor
      · intro h
        have h1 := (key q).mp h
        have h2 := (key q₁).mp hq₁
        obtain ⟨c1, hc1⟩ := h1
        obtain ⟨c2, hc2⟩ := h2
        have e : (3 : Int) ^ (oddCount v - oddCount w) * (c1 - c2)
            = (3 : Int) ^ (oddCount v - oddCount w) * c1
              - (3 : Int) ^ (oddCount v - oddCount w) * c2 := Int.mul_sub _ _ _
        have hsub : (3 : Int) ^ (oddCount v - oddCount w)
            ∣ (2 : Int) ^ v.length * (q - q₁) := by
          refine ⟨c1 - c2, ?_⟩
          have e2 : (2 : Int) ^ v.length * (q - q₁)
              = (d + (2 : Int) ^ v.length * q) - (d + (2 : Int) ^ v.length * q₁) := by
            rw [Int.mul_sub]
            omega
          rw [e2]
          omega
        exact three_pow_dvd_of_dvd_mul_two_pow hsub
      · intro h
        have h1 := (key q₁).mp hq₁
        obtain ⟨c, hc⟩ := h
        have hmul2 : (3 : Int) ^ (oddCount v - oddCount w)
            ∣ (2 : Int) ^ v.length * (q - q₁) :=
          ⟨(2 : Int) ^ v.length * c, by rw [hc]; ac_rfl⟩
        obtain ⟨c2, hc2⟩ := hmul2
        obtain ⟨c1, hc1⟩ := h1
        have e : (3 : Int) ^ (oddCount v - oddCount w) * (c1 + c2)
            = (3 : Int) ^ (oddCount v - oddCount w) * c1
              + (3 : Int) ^ (oddCount v - oddCount w) * c2 := Int.mul_add _ _ _
        apply (key q).mpr
        refine ⟨c1 + c2, ?_⟩
        have e2 : (2 : Int) ^ v.length * (q - q₁)
            = (d + (2 : Int) ^ v.length * q) - (d + (2 : Int) ^ v.length * q₁) := by
          rw [Int.mul_sub]
          omega
        omega
    · exact Or.inl hex

/-- [P3d] Exact difference formula: 3^t · D(q) = A·q + C. -/
theorem ap_difference {w v : List Bool} {n₀ y₀ : Int} (q : Int)
    (hint : (3 : Int) ^ oddCount v
      ∣ (2 : Int) ^ v.length * (y₀ + (3 : Int) ^ oddCount w * q) - wordB v) :
    (3 : Int) ^ oddCount v
        * (invVal v (y₀ + (3 : Int) ^ oddCount w * q)
          - (n₀ + (2 : Int) ^ w.length * q))
      = ((2 : Int) ^ v.length * (3 : Int) ^ oddCount w
          - (2 : Int) ^ w.length * (3 : Int) ^ oddCount v) * q
        + ((2 : Int) ^ v.length * y₀ - wordB v - (3 : Int) ^ oddCount v * n₀) := by
  have h1 : (3 : Int) ^ oddCount v
        * invVal v (y₀ + (3 : Int) ^ oddCount w * q)
      = (2 : Int) ^ v.length * (y₀ + (3 : Int) ^ oddCount w * q) - wordB v := by
    unfold invVal
    exact Int.mul_ediv_cancel' hint
  rw [Int.mul_sub, h1, Int.mul_add, Int.mul_add,
    show (2 : Int) ^ v.length * ((3 : Int) ^ oddCount w * q)
      = (2 : Int) ^ v.length * (3 : Int) ^ oddCount w * q from by ac_rfl,
    show (3 : Int) ^ oddCount v * ((2 : Int) ^ w.length * q)
      = (2 : Int) ^ w.length * (3 : Int) ^ oddCount v * q from by ac_rfl,
    show ((2 : Int) ^ v.length * (3 : Int) ^ oddCount w
        - (2 : Int) ^ w.length * (3 : Int) ^ oddCount v) * q
      = (2 : Int) ^ v.length * (3 : Int) ^ oddCount w * q
        - (2 : Int) ^ w.length * (3 : Int) ^ oddCount v * q
      from Int.sub_mul _ _ _]
  omega

/-- [P3e] Contractive regime (ρ < 1, A < 0): D is strictly decreasing in q,
    so once the competitor is smaller it stays smaller. -/
theorem ap_contractive {w v : List Bool} {n₀ y₀ : Int} {q₁ q₂ : Int}
    (h1 : (3 : Int) ^ oddCount v
      ∣ (2 : Int) ^ v.length * (y₀ + (3 : Int) ^ oddCount w * q₁) - wordB v)
    (h2 : (3 : Int) ^ oddCount v
      ∣ (2 : Int) ^ v.length * (y₀ + (3 : Int) ^ oddCount w * q₂) - wordB v)
    (hA : (2 : Int) ^ v.length * (3 : Int) ^ oddCount w
        - (2 : Int) ^ w.length * (3 : Int) ^ oddCount v < 0)
    (hlt : q₁ < q₂) :
    invVal v (y₀ + (3 : Int) ^ oddCount w * q₂) - (n₀ + (2 : Int) ^ w.length * q₂)
      < invVal v (y₀ + (3 : Int) ^ oddCount w * q₁)
        - (n₀ + (2 : Int) ^ w.length * q₁) := by
  have d1 := ap_difference (n₀ := n₀) q₁ h1
  have d2 := ap_difference (n₀ := n₀) q₂ h2
  have hA2 : ((2 : Int) ^ v.length * (3 : Int) ^ oddCount w
        - (2 : Int) ^ w.length * (3 : Int) ^ oddCount v) * q₂
      < ((2 : Int) ^ v.length * (3 : Int) ^ oddCount w
        - (2 : Int) ^ w.length * (3 : Int) ^ oddCount v) * q₁ := by
    have e : ((2 : Int) ^ v.length * (3 : Int) ^ oddCount w
          - (2 : Int) ^ w.length * (3 : Int) ^ oddCount v) * q₂
          - ((2 : Int) ^ v.length * (3 : Int) ^ oddCount w
            - (2 : Int) ^ w.length * (3 : Int) ^ oddCount v) * q₁
        = ((2 : Int) ^ v.length * (3 : Int) ^ oddCount w
          - (2 : Int) ^ w.length * (3 : Int) ^ oddCount v) * (q₂ - q₁) := by
      rw [← Int.mul_sub]
    have hneg : ((2 : Int) ^ v.length * (3 : Int) ^ oddCount w
          - (2 : Int) ^ w.length * (3 : Int) ^ oddCount v) * (q₂ - q₁) < 0 :=
      Int.mul_neg_of_neg_of_pos hA (by omega)
    omega
  rcases Classical.em
      (invVal v (y₀ + (3 : Int) ^ oddCount w * q₂) - (n₀ + (2 : Int) ^ w.length * q₂)
        < invVal v (y₀ + (3 : Int) ^ oddCount w * q₁)
          - (n₀ + (2 : Int) ^ w.length * q₁))
    with hlt2 | hcon
  · exact hlt2
  · have hle : invVal v (y₀ + (3 : Int) ^ oddCount w * q₁)
        - (n₀ + (2 : Int) ^ w.length * q₁)
        ≤ invVal v (y₀ + (3 : Int) ^ oddCount w * q₂)
          - (n₀ + (2 : Int) ^ w.length * q₂) := by omega
    have hnn : (0 : Int) ≤ (3 : Int) ^ oddCount v
        * ((invVal v (y₀ + (3 : Int) ^ oddCount w * q₂)
            - (n₀ + (2 : Int) ^ w.length * q₂))
          - (invVal v (y₀ + (3 : Int) ^ oddCount w * q₁)
            - (n₀ + (2 : Int) ^ w.length * q₁))) := by
      apply Int.mul_nonneg (by have := three_pow_pos (oddCount v); omega)
      omega
    have e : (3 : Int) ^ oddCount v
          * ((invVal v (y₀ + (3 : Int) ^ oddCount w * q₂)
              - (n₀ + (2 : Int) ^ w.length * q₂))
            - (invVal v (y₀ + (3 : Int) ^ oddCount w * q₁)
              - (n₀ + (2 : Int) ^ w.length * q₁)))
        = ((2 : Int) ^ v.length * (3 : Int) ^ oddCount w
            - (2 : Int) ^ w.length * (3 : Int) ^ oddCount v) * q₂
          - ((2 : Int) ^ v.length * (3 : Int) ^ oddCount w
            - (2 : Int) ^ w.length * (3 : Int) ^ oddCount v) * q₁ := by
      rw [Int.mul_sub]
      omega
    omega

/-- [P3f] Balanced regime (ρ = 1, A = 0): D is constant in q; this recovers
    same-length same-count dominance. -/
theorem ap_balanced {w v : List Bool} {n₀ y₀ : Int} {q₁ q₂ : Int}
    (h1 : (3 : Int) ^ oddCount v
      ∣ (2 : Int) ^ v.length * (y₀ + (3 : Int) ^ oddCount w * q₁) - wordB v)
    (h2 : (3 : Int) ^ oddCount v
      ∣ (2 : Int) ^ v.length * (y₀ + (3 : Int) ^ oddCount w * q₂) - wordB v)
    (hA : (2 : Int) ^ v.length * (3 : Int) ^ oddCount w
        - (2 : Int) ^ w.length * (3 : Int) ^ oddCount v = 0) :
    invVal v (y₀ + (3 : Int) ^ oddCount w * q₂) - (n₀ + (2 : Int) ^ w.length * q₂)
      = invVal v (y₀ + (3 : Int) ^ oddCount w * q₁)
        - (n₀ + (2 : Int) ^ w.length * q₁) := by
  have d1 := ap_difference (n₀ := n₀) q₁ h1
  have d2 := ap_difference (n₀ := n₀) q₂ h2
  have z1 : ((2 : Int) ^ v.length * (3 : Int) ^ oddCount w
        - (2 : Int) ^ w.length * (3 : Int) ^ oddCount v) * q₁ = 0 := by
    rw [hA]; omega
  have z2 : ((2 : Int) ^ v.length * (3 : Int) ^ oddCount w
        - (2 : Int) ^ w.length * (3 : Int) ^ oddCount v) * q₂ = 0 := by
    rw [hA]; omega
  have e1 : (3 : Int) ^ oddCount v
        * (invVal v (y₀ + (3 : Int) ^ oddCount w * q₁)
          - (n₀ + (2 : Int) ^ w.length * q₁))
      = (3 : Int) ^ oddCount v
        * (invVal v (y₀ + (3 : Int) ^ oddCount w * q₂)
          - (n₀ + (2 : Int) ^ w.length * q₂)) := by omega
  have hne : (3 : Int) ^ oddCount v ≠ 0 := by have := three_pow_pos (oddCount v); omega
  have f1 : invVal v (y₀ + (3 : Int) ^ oddCount w * q₁)
        - (n₀ + (2 : Int) ^ w.length * q₁)
      = (3 : Int) ^ oddCount v
        * (invVal v (y₀ + (3 : Int) ^ oddCount w * q₁)
          - (n₀ + (2 : Int) ^ w.length * q₁)) / (3 : Int) ^ oddCount v :=
    (Int.mul_ediv_cancel_left _ hne).symm
  have f2 : invVal v (y₀ + (3 : Int) ^ oddCount w * q₂)
        - (n₀ + (2 : Int) ^ w.length * q₂)
      = (3 : Int) ^ oddCount v
        * (invVal v (y₀ + (3 : Int) ^ oddCount w * q₂)
          - (n₀ + (2 : Int) ^ w.length * q₂)) / (3 : Int) ^ oddCount v :=
    (Int.mul_ediv_cancel_left _ hne).symm
  rw [e1] at f1
  exact f2.trans f1.symm

/-- [P3g] Expansive regime (ρ > 1, A > 0): D(q) < 0 only for q below an
    explicit bound — finitely many initial values only. -/
theorem ap_expansive {w v : List Bool} {n₀ y₀ : Int} {q : Int}
    (hint : (3 : Int) ^ oddCount v
      ∣ (2 : Int) ^ v.length * (y₀ + (3 : Int) ^ oddCount w * q) - wordB v)
    (hA : (2 : Int) ^ v.length * (3 : Int) ^ oddCount w
        - (2 : Int) ^ w.length * (3 : Int) ^ oddCount v > 0)
    (hneg : invVal v (y₀ + (3 : Int) ^ oddCount w * q)
        - (n₀ + (2 : Int) ^ w.length * q) < 0) :
    q < ((2 : Int) ^ v.length * y₀ - wordB v - (3 : Int) ^ oddCount v * n₀).natAbs + 1 := by
  have hdiff := ap_difference (n₀ := n₀) q hint
  have h3D : (3 : Int) ^ oddCount v
        * (invVal v (y₀ + (3 : Int) ^ oddCount w * q)
          - (n₀ + (2 : Int) ^ w.length * q)) < 0 := by
    have h1 : (0 : Int) < (3 : Int) ^ oddCount v
        * (-(invVal v (y₀ + (3 : Int) ^ oddCount w * q)
          - (n₀ + (2 : Int) ^ w.length * q))) :=
      Int.mul_pos (three_pow_pos _) (by omega)
    have h2 : (3 : Int) ^ oddCount v
          * (invVal v (y₀ + (3 : Int) ^ oddCount w * q)
            - (n₀ + (2 : Int) ^ w.length * q))
          + (3 : Int) ^ oddCount v
            * (-(invVal v (y₀ + (3 : Int) ^ oddCount w * q)
              - (n₀ + (2 : Int) ^ w.length * q))) = 0 := by
      rw [← Int.mul_add]
      omega
    omega
  rcases Classical.em
      (q < ((2 : Int) ^ v.length * y₀ - wordB v
        - (3 : Int) ^ oddCount v * n₀).natAbs + 1) with hlt | hcon
  · exact hlt
  · have hq0 : 0 ≤ q := by omega
    have hAq : q ≤ ((2 : Int) ^ v.length * (3 : Int) ^ oddCount w
        - (2 : Int) ^ w.length * (3 : Int) ^ oddCount v) * q := by
      have h1 : (0 : Int) ≤ (((2 : Int) ^ v.length * (3 : Int) ^ oddCount w
          - (2 : Int) ^ w.length * (3 : Int) ^ oddCount v) - 1) * q :=
        Int.mul_nonneg (by omega) hq0
      have h2 : (((2 : Int) ^ v.length * (3 : Int) ^ oddCount w
          - (2 : Int) ^ w.length * (3 : Int) ^ oddCount v) - 1) * q
          = ((2 : Int) ^ v.length * (3 : Int) ^ oddCount w
            - (2 : Int) ^ w.length * (3 : Int) ^ oddCount v) * q - q := by
        rw [Int.sub_mul, Int.one_mul]
      omega
    omega

#print axioms pow_add_int
#print axioms three_pow_dvd_of_dvd_mul_two_pow
#print axioms realizes_add_pow
#print axioms ap_integrality
#print axioms ap_integrality_cases
#print axioms ap_difference
#print axioms ap_contractive
#print axioms ap_balanced
#print axioms ap_expansive

/-! ## Priority 6 — Coalescence invariant + Collatz equivalence

Bounded envelope E_L(y) = min over |w| ≤ L of I_w(y) (integral, positive;
the empty word gives y, so 1 ≤ E_L(y) ≤ y) and bounded coalescence minimum
H_{K,L}(n) = min_{0≤i≤K} E_L(T^i(n)); the unbounded invariant H(n) is the
least element of {E(T^i(n)) : i ≥ 0}, and Collatz ⟺ ∀n≥1, H(n) = 1.
Definitions (envelope, invariant) are the definition coordinator's. -/

/-- [P6] All parity words of length k. -/
def allWords : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allWords k).flatMap (fun w => [false :: w, true :: w])

theorem allWords_length : ∀ (k : Nat) (w : List Bool), w ∈ allWords k → w.length = k := by
  intro k
  induction k with
  | zero =>
    intro w hw
    simp only [allWords, List.mem_singleton] at hw
    simp only [hw, List.length_nil]
  | succ k ih =>
    intro w hw
    simp only [allWords, List.mem_flatMap] at hw
    obtain ⟨w', hw', hwmem⟩ := hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hwmem
    rcases hwmem with rfl | rfl <;> simp only [List.length_cons, ih w' hw']

theorem allWords_complete : ∀ (k : Nat) (w : List Bool), w.length = k → w ∈ allWords k := by
  intro k
  induction k with
  | zero =>
    intro w hw
    cases w with
    | nil => simp [allWords]
    | cons b w' => simp at hw
  | succ k ih =>
    intro w hw
    cases w with
    | nil => simp at hw
    | cons b w' =>
      have hw' : w'.length = k := by simp only [List.length_cons] at hw; omega
      have hmem : w' ∈ allWords k := ih w' hw'
      simp only [allWords, List.mem_flatMap]
      exact ⟨w', hmem, by cases b <;> simp⟩

/-- [P6] All parity words of length ≤ L. -/
def wordsUpTo (L : Nat) : List (List Bool) :=
  (List.range (L + 1)).flatMap allWords

theorem wordsUpTo_mono {L L' : Nat} (h : L ≤ L') (w : List Bool) :
    w ∈ wordsUpTo L → w ∈ wordsUpTo L' := by
  intro hw
  simp only [wordsUpTo, List.mem_flatMap, List.mem_range] at hw ⊢
  obtain ⟨k, hk, hwk⟩ := hw
  exact ⟨k, by omega, hwk⟩

/-- [P6] Integral positive inverse values at clock bound L. -/
def envCandidates (L : Nat) (y : Int) : List Int :=
  ((wordsUpTo L).filter (fun w =>
    decide ((3 : Int) ^ oddCount w ∣ (2 : Int) ^ w.length * y - wordB w))).map
    (fun w => invVal w y)

theorem mem_envCandidates {L : Nat} {y m : Int} :
    m ∈ envCandidates L y ↔ ∃ w : List Bool, w ∈ wordsUpTo L ∧
      (3 : Int) ^ oddCount w ∣ (2 : Int) ^ w.length * y - wordB w ∧ invVal w y = m := by
  constructor
  · intro h
    simp only [envCandidates, List.mem_map, List.mem_filter] at h
    obtain ⟨w, hw, rfl⟩ := h
    exact ⟨w, hw.1, by simpa using hw.2, rfl⟩
  · intro h
    obtain ⟨w, hw, hdvd, rfl⟩ := h
    simp only [envCandidates, List.mem_map, List.mem_filter]
    exact ⟨w, ⟨hw, by simp [hdvd]⟩, rfl⟩

/-- [P6] Bounded cross-length envelope E_L(y). -/
def envL (L : Nat) (y : Int) : Int :=
  (envCandidates L y).foldl min y

theorem foldl_min_le_start : ∀ (l : List Int) (s : Int), l.foldl min s ≤ s := by
  intro l
  induction l with
  | nil =>
    intro s
    show s ≤ s
    omega
  | cons a l ih =>
    intro s
    show List.foldl min (min s a) l ≤ s
    have h1 := ih (min s a)
    have h2 := Int.min_le_left s a
    omega

theorem foldl_min_le_elem : ∀ (l : List Int) (s a : Int), a ∈ l → l.foldl min s ≤ a := by
  intro l
  induction l with
  | nil => intro s a h; simp at h
  | cons b l ih =>
    intro s a h
    simp only [List.mem_cons] at h
    rcases h with hba | h
    · rw [hba]
      show List.foldl min (min s b) l ≤ b
      have h1 := foldl_min_le_start l (min s b)
      have h2 := Int.min_le_right s b
      omega
    · exact ih (min s b) a h

theorem foldl_min_attained : ∀ (l : List Int) (s : Int),
    l.foldl min s = s ∨ ∃ a ∈ l, l.foldl min s = a := by
  intro l
  induction l with
  | nil => intro s; left; rfl
  | cons b l ih =>
    intro s
    have h := ih (min s b)
    have hmin : min s b = s ∨ min s b = b := by
      rw [Int.min_def]; split <;> omega
    rcases h with h | ⟨a, ha, h⟩
    · rcases hmin with hm | hm
      · left
        show l.foldl min (min s b) = s
        rw [h, hm]
      · right
        refine ⟨b, List.mem_cons_self, ?_⟩
        show l.foldl min (min s b) = b
        rw [h, hm]
    · right
      exact ⟨a, List.mem_cons_of_mem b ha, h⟩

theorem foldl_min_pos : ∀ (l : List Int) (s : Int),
    0 < s → (∀ a ∈ l, 0 < a) → 0 < l.foldl min s := by
  intro l
  induction l with
  | nil => intro s hs _; exact hs
  | cons b l ih =>
    intro s hs hall
    have hb : 0 < b := hall b (List.mem_cons_self)
    have hl : ∀ a ∈ l, 0 < a := fun a ha => hall a (List.mem_cons_of_mem b ha)
    have hmin : 0 < min s b := by
      rw [Int.min_def]; split <;> omega
    exact ih (min s b) hmin hl

theorem envL_le (L : Nat) (y : Int) : envL L y ≤ y :=
  foldl_min_le_start _ _

theorem envL_pos {L : Nat} {y : Int} (hy : 0 < y) : 0 < envL L y := by
  apply foldl_min_pos _ _ hy
  intro m hm
  rw [mem_envCandidates] at hm
  obtain ⟨w, -, hdvd, rfl⟩ := hm
  exact (integral_inverse_realizes w y hy hdvd).1

theorem envL_attained (L : Nat) (y : Int) :
    envL L y = y ∨ ∃ w : List Bool, w ∈ wordsUpTo L ∧
      (3 : Int) ^ oddCount w ∣ (2 : Int) ^ w.length * y - wordB w ∧
      envL L y = invVal w y := by
  have h := foldl_min_attained (envCandidates L y) y
  rcases h with h | ⟨m, hm, h⟩
  · left; exact h
  · right
    rw [mem_envCandidates] at hm
    obtain ⟨w, hw, hdvd, rfl⟩ := hm
    exact ⟨w, hw, hdvd, h⟩

theorem envL_mono_L {L L' : Nat} (h : L ≤ L') (y : Int) : envL L' y ≤ envL L y := by
  rcases envL_attained L y with h1 | ⟨w, hw, hdvd, h1⟩
  · rw [h1]; exact envL_le L' y
  · rw [h1]
    apply foldl_min_le_elem
    rw [mem_envCandidates]
    exact ⟨w, wordsUpTo_mono h w hw, hdvd, rfl⟩

/-- [P6] Minimum over a finite prefix of a Nat sequence. -/
def minOver (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | k + 1 => min (minOver f k) (f (k + 1))

theorem minOver_le {f : Nat → Nat} {K i : Nat} (h : i ≤ K) : minOver f K ≤ f i := by
  induction K with
  | zero =>
    have hi : i = 0 := by omega
    rw [hi]
    show f 0 ≤ f 0
    omega
  | succ K ih =>
    rcases Nat.lt_or_ge i (K + 1) with hlt | hge
    · show min (minOver f K) (f (K + 1)) ≤ f i
      have h1 := Nat.min_le_left (minOver f K) (f (K + 1))
      have h2 := ih (by omega)
      omega
    · have hi : i = K + 1 := by omega
      rw [hi]
      exact Nat.min_le_right _ _

theorem minOver_mono {f : Nat → Nat} {K K' : Nat} (h : K ≤ K') :
    minOver f K' ≤ minOver f K := by
  induction K' with
  | zero =>
    have hK : K = 0 := by omega
    rw [hK]
    omega
  | succ K' ih =>
    rcases Nat.lt_or_ge K (K' + 1) with hlt | hge
    · show min (minOver f K') (f (K' + 1)) ≤ minOver f K
      have h1 := Nat.min_le_left (minOver f K') (f (K' + 1))
      have h2 := ih (by omega)
      omega
    · have hK : K = K' + 1 := by omega
      rw [hK]
      omega

theorem min_le_min' {a b c d : Nat} (h1 : a ≤ c) (h2 : b ≤ d) : min a b ≤ min c d := by
  rw [Nat.min_def, Nat.min_def]
  split <;> split <;> omega

theorem minOver_mono_fun {f g : Nat → Nat} (h : ∀ i, g i ≤ f i) (K : Nat) :
    minOver g K ≤ minOver f K := by
  induction K with
  | zero => exact h 0
  | succ K ih =>
    show min (minOver g K) (g (K + 1)) ≤ min (minOver f K) (f (K + 1))
    exact min_le_min' ih (h (K + 1))

theorem minOver_ge {f : Nat → Nat} {K : Nat} (h : ∀ i : Nat, i ≤ K → 1 ≤ f i) :
    1 ≤ minOver f K := by
  induction K with
  | zero => exact h 0 (Nat.zero_le 0)
  | succ K ih =>
    have ih' : 1 ≤ minOver f K := ih (fun i hi => h i (by omega))
    have hK : 1 ≤ f (K + 1) := h (K + 1) (Nat.le_refl _)
    show 1 ≤ min (minOver f K) (f (K + 1))
    rw [Nat.min_def]
    split <;> omega

theorem stepN_pos {n : Nat} (h : 1 ≤ n) : 1 ≤ stepN n := by
  unfold stepN; split <;> omega

theorem iterN_pos : ∀ (k : Nat) (n : Nat), 1 ≤ n → 1 ≤ iterN k n := by
  intro k
  induction k with
  | zero => intro n h; exact h
  | succ k ih => intro n h; exact ih (stepN n) (stepN_pos h)

/-- [P6] Bounded coalescence minimum H_{K,L}(n). -/
def coalH (K L : Nat) (n : Nat) : Nat :=
  minOver (fun i => (envL L ((iterN i n : Nat) : Int)).toNat) K

theorem coalH_le (K L : Nat) (n : Nat) : coalH K L n ≤ n := by
  have h0 : coalH K L n ≤ (envL L ((iterN 0 n : Nat) : Int)).toNat :=
    minOver_le (Nat.zero_le K)
  have h1 : (envL L ((iterN 0 n : Nat) : Int)).toNat ≤ n := by
    have e : (iterN 0 n : Nat) = n := rfl
    rw [e]
    have hle : envL L ((n : Nat) : Int) ≤ ((n : Nat) : Int) := envL_le L _
    omega
  omega

theorem coalH_pos {K L : Nat} {n : Nat} (hn : 1 ≤ n) : 1 ≤ coalH K L n := by
  apply minOver_ge
  intro i _
  have hpos : 0 < envL L ((iterN i n : Nat) : Int) :=
    envL_pos (by have := iterN_pos i n hn; omega)
  omega

theorem coalH_mono_K {K K' L : Nat} (h : K ≤ K') (n : Nat) :
    coalH K' L n ≤ coalH K L n :=
  minOver_mono h

theorem coalH_mono_L {K L L' : Nat} (h : L ≤ L') (n : Nat) :
    coalH K L' n ≤ coalH K L n := by
  apply minOver_mono_fun
  intro i
  exact Int.toNat_le_toNat (envL_mono_L h _)

#print axioms allWords_length
#print axioms allWords_complete
#print axioms wordsUpTo_mono
#print axioms mem_envCandidates
#print axioms envL_le
#print axioms envL_pos
#print axioms envL_attained
#print axioms envL_mono_L
#print axioms minOver_le
#print axioms minOver_mono
#print axioms minOver_mono_fun
#print axioms minOver_ge
#print axioms coalH_le
#print axioms coalH_pos
#print axioms coalH_mono_K
#print axioms coalH_mono_L

/-! ## Priority 6 (unbounded) — the invariant H(n) and Collatz equivalence -/

theorem exists_least_nat {S : Nat → Prop} (hne : ∃ n, S n) :
    ∃ m, S m ∧ ∀ k, S k → m ≤ k := by
  obtain ⟨n₀, hn₀⟩ := hne
  have key : ∀ n : Nat, (∃ k, k ≤ n ∧ S k) → ∃ m, S m ∧ ∀ k, S k → m ≤ k := by
    intro n
    induction n with
    | zero =>
      intro h
      obtain ⟨k, hk, hSk⟩ := h
      have hk0 : k = 0 := by omega
      subst hk0
      exact ⟨0, hSk, fun k _ => Nat.zero_le k⟩
    | succ n ih =>
      intro h
      rcases Classical.em (∃ k, k ≤ n ∧ S k) with hle | hle
      · exact ih hle
      · obtain ⟨k, hk, hSk⟩ := h
        have hk2 : k = n + 1 := by
          rcases Nat.lt_or_ge k (n + 1) with hlt | hge
          · exact absurd ⟨k, by omega, hSk⟩ hle
          · omega
        subst hk2
        refine ⟨n + 1, hSk, ?_⟩
        intro k hSk
        rcases Nat.lt_or_ge k (n + 1) with hlt | hge
        · exact absurd ⟨k, by omega, hSk⟩ hle
        · omega
  exact key n₀ ⟨n₀, Nat.le_refl n₀, hn₀⟩

theorem invVal_nil (y : Int) : invVal [] y = y := by
  unfold invVal
  simp only [List.length_nil, oddCount, wordB, pow_zero_int, Int.one_mul, Int.sub_zero]
  omega

theorem envInf_nonempty {y : Int} (hy : 0 < y) :
    ∃ m : Nat, ∃ w : List Bool,
      (3 : Int) ^ oddCount w ∣ (2 : Int) ^ w.length * y - wordB w ∧
      invVal w y = (m : Int) := by
  refine ⟨y.toNat, [], ?_, ?_⟩
  · simp only [oddCount, wordB, List.length_nil, pow_zero_int, Int.one_mul, Int.sub_zero]
    exact ⟨y, by omega⟩
  · rw [invVal_nil]
    exact (Int.toNat_of_nonneg (by omega : (0 : Int) ≤ y)).symm

/-- [P6] Unbounded cross-length envelope E(y): least positive inverse value. -/
noncomputable def envInf (y : Int) : Nat :=
  if hy : 0 < y then Classical.choose (exists_least_nat (envInf_nonempty hy)) else 0

theorem envInf_spec {y : Int} (hy : 0 < y) :
    (∃ w : List Bool, (3 : Int) ^ oddCount w ∣ (2 : Int) ^ w.length * y - wordB w ∧
      invVal w y = (envInf y : Int))
    ∧ ∀ m : Nat, (∃ w : List Bool, (3 : Int) ^ oddCount w ∣ (2 : Int) ^ w.length * y - wordB w ∧
      invVal w y = (m : Int)) → envInf y ≤ m := by
  have h := Classical.choose_spec (exists_least_nat (envInf_nonempty hy))
  have e : envInf y = Classical.choose (exists_least_nat (envInf_nonempty hy)) := by
    unfold envInf
    rw [dite_eq_left hy]
  rw [e]
  exact h

theorem envInf_pos {y : Int} (hy : 0 < y) : 1 ≤ envInf y := by
  obtain ⟨⟨w, hw, hval⟩, -⟩ := envInf_spec hy
  have hR := (integral_inverse_realizes w y hy hw).2.2
  rw [hval] at hR
  rcases Nat.eq_zero_or_pos (envInf y) with h0 | hpos
  · exfalso
    rw [h0] at hR
    have hz : ((0 : Nat) : Int) = 0 := rfl
    rw [hz] at hR
    have hle := iterZ_nonpos w.length 0 (by omega : (0 : Int) ≤ 0)
    omega
  · exact hpos

theorem envInf_le {y : Int} (hy : 0 < y) : (envInf y : Int) ≤ y := by
  have hmem : ∃ w : List Bool, (3 : Int) ^ oddCount w ∣ (2 : Int) ^ w.length * y - wordB w ∧
      invVal w y = ((y.toNat : Nat) : Int) := by
    refine ⟨[], ?_, ?_⟩
    · simp only [oddCount, wordB, List.length_nil, pow_zero_int, Int.one_mul, Int.sub_zero]
      exact ⟨y, by omega⟩
    · rw [invVal_nil]
      exact (Int.toNat_of_nonneg (by omega : (0 : Int) ≤ y)).symm
  have h := (envInf_spec hy).2 y.toNat hmem
  have h2 : ((y.toNat : Nat) : Int) = y := Int.toNat_of_nonneg (by omega : (0 : Int) ≤ y)
  omega

theorem invVal_append_num_false {w : List Bool} {n : Int} (h : n % 2 = 0) :
    (2 : Int) ^ (w.length + 1) * tInt n - wordB (w ++ [false])
      = (2 : Int) ^ w.length * n - wordB w := by
  have ht : tInt n = n / 2 := by unfold tInt; split <;> omega
  have h2 : (2 : Int) ^ (w.length + 1) * (n / 2) = (2 : Int) ^ w.length * n := by
    rw [pow_succ_int,
      show (2 : Int) ^ w.length * 2 * (n / 2)
        = (2 : Int) ^ w.length * (2 * (n / 2)) from by ac_rfl,
      ← show n = 2 * (n / 2) from by omega]
  rw [wordB_append_false, ht, h2]

theorem invVal_append_num_true {w : List Bool} {n : Int} (h : n % 2 = 1) :
    (2 : Int) ^ (w.length + 1) * tInt n - wordB (w ++ [true])
      = 3 * ((2 : Int) ^ w.length * n - wordB w) := by
  have ht : tInt n = (3 * n + 1) / 2 := by unfold tInt; split <;> omega
  have h2 : (2 : Int) ^ (w.length + 1) * ((3 * n + 1) / 2)
      = 3 * ((2 : Int) ^ w.length * n) + (2 : Int) ^ w.length := by
    have hn2 : (3 : Int) * n + 1 = 2 * ((3 * n + 1) / 2) := by omega
    rw [pow_succ_int,
      show (2 : Int) ^ w.length * 2 * ((3 * n + 1) / 2)
        = (2 : Int) ^ w.length * (2 * ((3 * n + 1) / 2)) from by ac_rfl,
      ← hn2,
      show (2 : Int) ^ w.length * (3 * n + 1)
        = (2 : Int) ^ w.length * (3 * n) + (2 : Int) ^ w.length * 1 from Int.mul_add _ _ _,
      show (2 : Int) ^ w.length * (3 * n) = 3 * ((2 : Int) ^ w.length * n) from by ac_rfl,
      show (2 : Int) ^ w.length * 1 = (2 : Int) ^ w.length from by omega]
  rw [wordB_append_true, ht, h2]
  omega

/-- [P6] Appending the step n → T(n) preserves the inverse value. -/
theorem invVal_append_step_false {w : List Bool} {n : Int} (h : n % 2 = 0) :
    invVal (w ++ [false]) (tInt n) = invVal w n := by
  unfold invVal
  rw [List.length_append, List.length_singleton, oddCount_append_false,
    invVal_append_num_false h]

theorem invVal_append_step_true {w : List Bool} {n : Int}
    (hint : (3 : Int) ^ oddCount w ∣ (2 : Int) ^ w.length * n - wordB w)
    (h : n % 2 = 1) :
    invVal (w ++ [true]) (tInt n) = invVal w n := by
  have hQ : (3 : Int) ^ oddCount w * invVal w n
      = (2 : Int) ^ w.length * n - wordB w := by
    unfold invVal
    exact Int.mul_ediv_cancel' hint
  unfold invVal
  rw [List.length_append, List.length_singleton, oddCount_append_true,
    invVal_append_num_true h, pow_succ_int, ← hQ,
    show (3 : Int) * ((3 : Int) ^ oddCount w * invVal w n)
      = (3 : Int) ^ oddCount w * 3 * invVal w n from by ac_rfl,
    Int.mul_ediv_cancel_left _ (show (3 : Int) ^ oddCount w * 3 ≠ 0 by
      have := three_pow_pos (oddCount w); omega),
    Int.mul_ediv_cancel_left _ (show (3 : Int) ^ oddCount w ≠ 0 by
      have := three_pow_pos (oddCount w); omega)]

/-- [P6] The unbounded envelope does not increase along a forward step. -/
theorem envInf_step_le {n : Int} (hn : 0 < n) :
    envInf (tInt n) ≤ envInf n := by
  have hTn : 0 < tInt n := tInt_pos hn
  obtain ⟨⟨w, hw, hval⟩, -⟩ := envInf_spec hn
  have hminT := (envInf_spec hTn).2
  have hQ : (3 : Int) ^ oddCount w * invVal w n
      = (2 : Int) ^ w.length * n - wordB w := by
    unfold invVal
    exact Int.mul_ediv_cancel' hw
  rcases Classical.em (n % 2 = 0) with hpar | hpar
  · have hstep : invVal (w ++ [false]) (tInt n) = invVal w n :=
      invVal_append_step_false hpar
    have hdvd : (3 : Int) ^ oddCount (w ++ [false])
        ∣ (2 : Int) ^ (w ++ [false]).length * tInt n - wordB (w ++ [false]) := by
      rw [oddCount_append_false]
      refine ⟨invVal w n, ?_⟩
      rw [List.length_append, List.length_singleton, invVal_append_num_false hpar]
      exact hQ.symm
    exact hminT (envInf n) ⟨w ++ [false], hdvd, by rw [hstep, hval]⟩
  · have hpar1 : n % 2 = 1 := by omega
    have hstep : invVal (w ++ [true]) (tInt n) = invVal w n :=
      invVal_append_step_true hw hpar1
    have hdvd : (3 : Int) ^ oddCount (w ++ [true])
        ∣ (2 : Int) ^ (w ++ [true]).length * tInt n - wordB (w ++ [true]) := by
      rw [oddCount_append_true]
      refine ⟨invVal w n, ?_⟩
      rw [List.length_append, List.length_singleton, invVal_append_num_true hpar1,
        pow_succ_int]
      have e : (3 : Int) * ((2 : Int) ^ w.length * n - wordB w)
          = (3 : Int) ^ oddCount w * 3 * invVal w n := by
        rw [← hQ]; ac_rfl
      omega
    exact hminT (envInf n) ⟨w ++ [true], hdvd, by rw [hstep, hval]⟩

theorem stepN_cast (n : Nat) : ((stepN n : Nat) : Int) = tInt (n : Int) := by
  have hcast : ((n % 2 : Nat) : Int) = ((n : Int) % 2) := Int.natCast_emod n 2
  unfold stepN tInt
  split <;> omega

theorem iterN_stepN : ∀ (k : Nat) (n : Nat), iterN k (stepN n) = stepN (iterN k n) := by
  intro k
  induction k with
  | zero => intro n; rfl
  | succ k ih =>
    intro n
    show iterN k (stepN (stepN n)) = stepN (iterN k (stepN n))
    rw [ih]

theorem iterZ_one_two (k : Nat) :
    (iterZ k 1 = 1 ∨ iterZ k 1 = 2) ∧ (iterZ k 2 = 1 ∨ iterZ k 2 = 2) := by
  induction k with
  | zero => exact ⟨Or.inl rfl, Or.inr rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have e1 : iterZ (k + 1) 1 = iterZ k 2 := by
      show iterZ k (tInt 1) = iterZ k 2
      rw [show tInt 1 = 2 from by unfold tInt; split <;> omega]
    have e2 : iterZ (k + 1) 2 = iterZ k 1 := by
      show iterZ k (tInt 2) = iterZ k 1
      rw [show tInt 2 = 1 from by unfold tInt; split <;> omega]
    rw [e1, e2]
    exact ⟨h2, h1⟩

/-- [P6] The Collatz conjecture, stated with the repo's step map. -/
def reachesOne (n : Nat) : Prop := ∃ k : Nat, iterN k n = 1

def collatzConjecture : Prop := ∀ n : Nat, 1 ≤ n → reachesOne n

/-- [P6] Unbounded coalescence invariant H(n): least envelope value on the orbit. -/
noncomputable def coalHInf (n : Nat) : Nat :=
  if _hn : 1 ≤ n then
    Classical.choose (exists_least_nat (S := fun m : Nat => ∃ i : Nat,
      envInf ((iterN i n : Nat) : Int) = m)
      ⟨envInf ((n : Nat) : Int), 0, rfl⟩)
  else 0

theorem coalHInf_spec {n : Nat} (hn : 1 ≤ n) :
    (∃ i : Nat, envInf ((iterN i n : Nat) : Int) = coalHInf n)
    ∧ ∀ m : Nat, (∃ i : Nat, envInf ((iterN i n : Nat) : Int) = m) → coalHInf n ≤ m := by
  have h := Classical.choose_spec (exists_least_nat (S := fun m : Nat => ∃ i : Nat,
    envInf ((iterN i n : Nat) : Int) = m)
    ⟨envInf ((n : Nat) : Int), 0, rfl⟩)
  have e : coalHInf n = Classical.choose (exists_least_nat (S := fun m : Nat => ∃ i : Nat,
      envInf ((iterN i n : Nat) : Int) = m)
      ⟨envInf ((n : Nat) : Int), 0, rfl⟩) := by
    unfold coalHInf
    rw [dite_eq_left hn]
  rw [e]
  exact h

/-- [P6] H is constant along the forward orbit. -/
theorem coalHInf_step {n : Nat} (hn : 1 ≤ n) :
    coalHInf (stepN n) = coalHInf n := by
  have hTn : 1 ≤ stepN n := stepN_pos hn
  obtain ⟨⟨i₀, hi₀⟩, hmin⟩ := coalHInf_spec hn
  obtain ⟨⟨j₀, hj₀⟩, hminT⟩ := coalHInf_spec hTn
  have hle1 : coalHInf n ≤ coalHInf (stepN n) := by
    have e : iterN j₀ (stepN n) = iterN (j₀ + 1) n := rfl
    rw [e] at hj₀
    exact hmin _ ⟨j₀ + 1, hj₀⟩
  have hle2 : coalHInf (stepN n) ≤ coalHInf n := by
    rcases Nat.eq_zero_or_pos i₀ with hi | hi
    · have hi₀' : envInf ((n : Nat) : Int) = coalHInf n := by
        rw [hi] at hi₀
        have e : (iterN 0 n : Nat) = n := rfl
        rw [e] at hi₀
        exact hi₀
      have h1 : envInf (tInt (n : Int)) ≤ envInf ((n : Nat) : Int) :=
        envInf_step_le (by omega : (0 : Int) < (n : Int))
      have h2 : coalHInf (stepN n) ≤ envInf (tInt (n : Int)) := by
        apply hminT
        refine ⟨0, ?_⟩
        have e1 : (iterN 0 (stepN n) : Nat) = stepN n := rfl
        have e2 : ((stepN n : Nat) : Int) = tInt (n : Int) := stepN_cast n
        rw [e1, e2]
      omega
    · obtain ⟨j, rfl⟩ : ∃ j, i₀ = j + 1 := ⟨i₀ - 1, by omega⟩
      have e : iterN (j + 1) n = iterN j (stepN n) := rfl
      rw [e] at hi₀
      exact hminT _ ⟨j, hi₀⟩
  omega

/-- [P6] Collatz ⟺ every H(n) is 1. -/
theorem collatz_equiv :
    collatzConjecture ↔ ∀ n : Nat, 1 ≤ n → coalHInf n = 1 := by
  constructor
  · intro hcoll n hn
    obtain ⟨k, hk⟩ := hcoll n hn
    have hle : coalHInf n ≤ envInf ((iterN k n : Nat) : Int) :=
      (coalHInf_spec hn).2 _ ⟨k, rfl⟩
    rw [hk] at hle
    have h1 : envInf ((1 : Nat) : Int) = 1 := by
      have hle1 : (envInf ((1 : Nat) : Int) : Int) ≤ ((1 : Nat) : Int) :=
        envInf_le (by omega : (0 : Int) < ((1 : Nat) : Int))
      have hpos : 1 ≤ envInf ((1 : Nat) : Int) :=
        envInf_pos (by omega : (0 : Int) < ((1 : Nat) : Int))
      omega
    rw [h1] at hle
    have hpos : 1 ≤ coalHInf n := by
      obtain ⟨⟨i₀, hi₀⟩, -⟩ := coalHInf_spec hn
      have h1 : 1 ≤ envInf ((iterN i₀ n : Nat) : Int) :=
        envInf_pos (by have := iterN_pos i₀ n hn; omega)
      omega
    omega
  · intro h n hn
    have hH := h n hn
    obtain ⟨⟨i₀, hi₀⟩, -⟩ := coalHInf_spec hn
    have henv : envInf ((iterN i₀ n : Nat) : Int) = 1 := by omega
    obtain ⟨⟨w, hw, hval⟩, -⟩ := envInf_spec
      (by have := iterN_pos i₀ n hn; omega : (0 : Int) < ((iterN i₀ n : Nat) : Int))
    rw [henv] at hval
    have h1 : ((1 : Nat) : Int) = 1 := by omega
    rw [h1] at hval
    have hR := (integral_inverse_realizes w ((iterN i₀ n : Nat) : Int)
      (by have := iterN_pos i₀ n hn; omega) hw)
    obtain ⟨-, -, hRy⟩ := hR
    rw [hval] at hRy
    have h12 := (iterZ_one_two w.length).1
    rw [hRy] at h12
    rcases h12 with hy | hy
    · refine ⟨i₀, ?_⟩
      have hy1 : iterN i₀ n = 1 := by omega
      exact hy1
    · refine ⟨i₀ + 1, ?_⟩
      have hy2 : iterN i₀ n = 2 := by omega
      have hs : stepN 2 = 1 := by unfold stepN; split <;> omega
      calc iterN (i₀ + 1) n = stepN (iterN i₀ n) := by
              show iterN i₀ (stepN n) = stepN (iterN i₀ n)
              exact iterN_stepN i₀ n
        _ = stepN 2 := by rw [hy2]
        _ = 1 := hs

#print axioms exists_least_nat
#print axioms invVal_nil
#print axioms envInf_nonempty
#print axioms envInf_spec
#print axioms envInf_pos
#print axioms envInf_le
#print axioms invVal_append_num_false
#print axioms invVal_append_num_true
#print axioms invVal_append_step_false
#print axioms invVal_append_step_true
#print axioms envInf_step_le
#print axioms stepN_cast
#print axioms iterN_stepN
#print axioms iterZ_one_two
#print axioms coalHInf_spec
#print axioms coalHInf_step
#print axioms collatz_equiv
end BackwardM12
