import Init

/-! # Lemma B witness blocker — Velazquez Def-6.3 positive-gap refinement

Label (exact): "Def-6.3 pre-report refinement only; computational replay,
Lean pending." This file is the Lean-pending piece: one reusable theorem.

## What is proved

`lemmaB_witness_blocks_finite_refinement`: if a subclass `S` (a predicate on
`Nat`) carries a valid Lemma B witness, then `S` admits no finite refinement
cover by positive-gap affine leaves, at any depth. The conclusion is
quantified over all finite refinements (all finite leaf lists, all leaf
moduli `2^m`, all certificate depths `c`).

This is the blocker that makes one witness per parent sufficient: the
per-parent audit (M18, computational) only has to supply one valid witness
for one mathematical subclass of each parent; it does not have to formalize
the 2.19M-row census. Witness *construction* (nested-cylinder induction
producing `ξ`, prefix enumeration) is NOT in this file — witness validity is
hypothesis/data, exactly as Sven directed. What the audit must supply to
instantiate is spelled out in `LemmaBWitness` below.

## Definitions pinned to M1/M18 operational form

Source: `~/workspace/collatz/velazquez-r0159/VELAZQUEZ-R0159.md` (Lemmas A–B)
and `~/workspace/collatz/velazquez-m18/VELAZQUEZ-M18.md` (generalization
`22 ↦ c+1`). Operational form used there:

* A positive-gap leaf is an affine certificate `U(n) = (3^o·n + b)/2^c`
  ending in a halving, valuation-forced on a coset mod `2^m`, with positive
  gap `G = 2^c − 3^o > 0`, threshold `B = ceil(b/G) ≤ H` (`H = 200001`, the
  direct-bridge height), and integrality forcing `c ≤ m` (M1 Lemma A; the
  author's forcing modulus `2^(c+1)` would impose `c ≤ m − 1` in this
  notation — the weaker `c ≤ m` is what M1's classification used, and the
  blocker below needs neither bound; it is recorded in the leaf structure
  for fidelity and is not used in the proof).
* `pref n c` is the number `o` of odd (tripling) steps in `n`'s
  shortcut-step sequence up to and including the `c`-th halving — M1's
  halving-ending prefix counts `(o, c)`. It is a parameter: this file does
  not define Collatz dynamics. Leaf validity says the certificate counts
  match the actual prefix counts on the leaf coset; witness forcing says
  integers in the `ξ`-cylinder mod `2^(c+1)` share `ξ`'s prefix counts to
  `c` halvings (M1's parity argument: before each step the halving count is
  `≤ c − 1`, so states differ by an even integer — same parity, same step).
* A Lemma B witness is the 2-adic `ξ` in the subclass, represented by its
  nested cylinders `base K` (residue of `ξ` mod `2^K`, in arithmetic-
  progression form), its prefix odd-counts `oddCount c`, with every
  halving-prefix gap negative: `G = 2^c − 3^(oddCount c) < 0` for `c ≥ 1`
  (M1: initial segment by enumeration; each appended `(odd step, one
  halving)` multiplies `2^c/3^o` by `2/3`, starting below 1).
* A finite refinement cover is a finite list of positive-gap leaves whose
  cosets cover every subclass member `n > H` (members `≤ H` are covered by
  the direct bridge, per M1 Lemma A).

Correspondence to Velazquez Def 6.3 as stated in the source: M1/M18 work
with the operational form above (decision tree of positive-gap affine
leaves, Def-6.3 refinement). If Def 6.3 as stated differs in forcing modulus
(`2^(c+1)` vs `2^c`) or threshold convention, the theorem below is proved
against the operational form; the proof uses only: leaf gap `> 0`, leaf
validity on its coset, cover of members `> H`, witness forcing, witness
gap `< 0`, and cylinders inside the subclass. Any Def-6.3 cover in the
author's stricter forcing form is in particular an operational cover with
the same leaves, so the blocker applies to it a fortiori — that inclusion
is stated here in prose, not formalized, because the author's exact
statement is not in the archive (per the cover record).

## Implicit hypothesis surfaced

M1's proof says "some leaf `L` contains `ξ`". Formalized here without
2-adic machinery: choose a cylinder depth `K` exceeding every leaf's
certificate depth `c` (finite list, so such `K` exists), take an integer
`n` in the depth-`K` cylinder with `n > H`; the cover puts `n` in some
leaf, and `n ≡ ξ (mod 2^(c+1))` for that leaf's `c < K`, so forcing
applies. No compactness/pigeonhole step is needed. The one hypothesis M1
leaves implicit and this file makes explicit: witness cylinders at
sufficient depth lie inside the subclass (`cyl_subset`), i.e. `ξ` is in the
subclass's 2-adic closure and the subclass is a union of deep cylinders
(true for a coset subclass, which is the M1/M18 setting).
-/

namespace Collatz.LemmaB

/-- The gap `G = 2^c - 3^o` of a halving-ending prefix with `o` odd steps
and `c` halvings (M1 notation). -/
def gap (o c : Nat) : Int := 2 ^ c - 3 ^ o

/-- A positive-gap affine leaf certificate on a coset mod `2^m`, in M1/M18
operational form. `pref n c` = odd-step count of `n`'s halving-ending
prefix with `c` halvings. `H` = direct-bridge height (`200001` in M1/M18,
kept as a parameter). -/
structure PositiveGapLeaf (S : Nat → Prop) (pref : Nat → Nat → Nat) (H : Nat) where
  /-- Leaf coset modulus exponent: coset is `n % 2^m = r`. -/
  m : Nat
  /-- Leaf coset residue. -/
  r : Nat
  /-- Odd-step count `o` of the certificate prefix. -/
  o : Nat
  /-- Halving count `c` of the certificate prefix. -/
  c : Nat
  /-- Affine offset `b` in `U(n) = (3^o * n + b) / 2^c`. -/
  b : Nat
  /-- Positive gap: `G = 2^c - 3^o > 0`. -/
  gap_pos : 3 ^ o < 2 ^ c
  /-- Integrality on the coset forces `c ≤ m` (M1 Lemma A). Recorded for
  fidelity; the blocker proof does not use it. -/
  c_le_m : c ≤ m
  /-- Threshold `ceil(b / G) ≤ H`, in the equivalent form `b ≤ H * G`
  (valid since `G > 0`), written without subtraction. -/
  threshold : b + H * 3 ^ o ≤ H * 2 ^ c
  /-- Certificate validity: on the leaf coset, the certificate counts are
  the actual halving-prefix counts. -/
  valid : ∀ n, S n → n % 2 ^ m = r → pref n c = o

/-- A finite Def-6.3 refinement cover of subclass `S`: finitely many
positive-gap leaves whose cosets cover every member `n > H`. -/
structure FiniteRefinement (S : Nat → Prop) (pref : Nat → Nat → Nat) (H : Nat) where
  leaves : List (PositiveGapLeaf S pref H)
  covers : ∀ n, S n → H < n →
    ∃ leaf ∈ leaves, n % 2 ^ leaf.m = leaf.r

/-- A valid Lemma B witness for subclass `S`: the 2-adic `ξ` represented by
nested cylinder bases, with prefix odd-counts and every halving-prefix gap
negative. This structure is exactly what a per-parent audit must supply
(one witness for one mathematical subclass per parent) to instantiate the
blocker theorem. -/
structure LemmaBWitness (S : Nat → Prop) (pref : Nat → Nat → Nat) where
  /-- Subclass depth: cylinders at depth `≥ depth` lie inside `S`
  (for a coset subclass mod `2^(c+1)`, `depth = c + 1`). -/
  depth : Nat
  /-- `base K` = residue of `ξ` mod `2^K` (any representative). -/
  base : Nat → Nat
  /-- `oddCount c` = odd-step count of `ξ`'s prefix with `c` halvings. -/
  oddCount : Nat → Nat
  /-- Cylinders nest: `base (K+1) ≡ base K (mod 2^K)`. -/
  nested : ∀ K, ∃ q, base (K + 1) = base K + q * 2 ^ K
  /-- Deep cylinders lie inside the subclass. -/
  cyl_subset : ∀ K, depth ≤ K → ∀ t, S (base K + t * 2 ^ K)
  /-- Prefix forcing (M1 parity argument): an integer in the `ξ`-cylinder
  mod `2^(c+1)` has `ξ`'s prefix counts to `c` halvings. -/
  forcing : ∀ n c, (∃ k, n = base (c + 1) + k * 2 ^ (c + 1)) →
    pref n c = oddCount c
  /-- Every halving-prefix gap of `ξ` is negative: `2^c < 3^(oddCount c)`
  for `c ≥ 1` (M1 Lemma B: enumeration on the common prefix, then each
  appended one multiplies `2^c / 3^o` by `2/3`). -/
  gap_neg : ∀ c, 0 < c → 2 ^ c < 3 ^ oddCount c

private theorem pow_succ_nat (a k : Nat) : a ^ (k + 1) = a ^ k * a := rfl

private theorem pow_add_nat (a m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    show a ^ (m + n + 1) = a ^ m * a ^ (n + 1)
    rw [pow_succ_nat, ih, pow_succ_nat, Nat.mul_assoc]

private theorem pow_two_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => exact Nat.one_pos
  | succ k ih =>
    rw [pow_succ_nat]
    exact Nat.mul_pos ih (by decide)

private theorem pow_three_pos (k : Nat) : 0 < 3 ^ k := by
  induction k with
  | zero => exact Nat.one_pos
  | succ k ih =>
    rw [pow_succ_nat]
    exact Nat.mul_pos ih (by decide)

/-- Nested cylinders: `base K` lies in the depth-`m` cylinder for `m ≤ K`. -/
private theorem base_mem_cylinder {base : Nat → Nat}
    (nested : ∀ K, ∃ q, base (K + 1) = base K + q * 2 ^ K)
    {m K : Nat} (hmK : m ≤ K) :
    ∃ q, base K = base m + q * 2 ^ m := by
  induction K with
  | zero =>
    have : m = 0 := Nat.eq_zero_of_le_zero hmK
    subst this
    exact ⟨0, by simp⟩
  | succ K ih =>
    by_cases h : m ≤ K
    · obtain ⟨q₁, hq₁⟩ := ih h
      obtain ⟨q₂, hq₂⟩ := nested K
      refine ⟨q₁ + q₂ * 2 ^ (K - m), ?_⟩
      rw [hq₂, hq₁]
      have hpow : 2 ^ K = 2 ^ m * 2 ^ (K - m) := by
        rw [← pow_add_nat, Nat.add_sub_cancel' h]
      rw [hpow, Nat.add_mul]
      ac_rfl
    · have : m = K + 1 := by omega
      subst this
      exact ⟨0, by simp⟩

/-- Some depth exceeds the subclass depth and every leaf's certificate
depth (finite list). -/
private theorem exists_depth_bound {S : Nat → Prop} {pref : Nat → Nat → Nat} {H : Nat}
    (leaves : List (PositiveGapLeaf S pref H)) (depth : Nat) :
    ∃ K, depth ≤ K ∧ ∀ leaf ∈ leaves, leaf.c < K := by
  induction leaves with
  | nil => exact ⟨depth, Nat.le_refl depth, fun leaf h => by simp at h⟩
  | cons leaf rest ih =>
    obtain ⟨K, hK, hbound⟩ := ih
    refine ⟨max K (leaf.c + 1), Nat.le_trans hK (Nat.le_max_left _ _), ?_⟩
    intro l hl
    simp only [List.mem_cons] at hl
    cases hl with
    | inl h =>
      subst h
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
    | inr hl =>
      exact Nat.lt_of_lt_of_le (hbound l hl) (Nat.le_max_left _ _)

/-- **Lemma B blocker (reusable theorem).** A valid Lemma B witness blocks
every finite refinement of its subclass: if subclass `S` carries a witness
(2-adic `ξ` in `S` with every halving-prefix gap negative, prefix forcing,
deep cylinders inside `S`), then no finite list of positive-gap affine
leaves covers the members of `S` above the bridge height `H`, at any
refinement depth.

Label: Def-6.3 pre-report refinement only; computational replay, Lean
pending — this theorem is the Lean piece; witness supply per parent remains
the computational audit's job. -/
theorem lemmaB_witness_blocks_finite_refinement
    {S : Nat → Prop} {pref : Nat → Nat → Nat} {H : Nat}
    (w : LemmaBWitness S pref) :
    ¬ Nonempty (FiniteRefinement S pref H) := by
  intro h
  obtain ⟨ref⟩ := h
  obtain ⟨K, hdepth, hbound⟩ := exists_depth_bound ref.leaves w.depth
  -- An integer in the depth-K cylinder, above the bridge height.
  obtain ⟨n, hn⟩ : ∃ n, n = w.base K + (H + 1) * 2 ^ K := ⟨_, rfl⟩
  have hnS : S n := by
    rw [hn]
    exact w.cyl_subset K hdepth (H + 1)
  have hnH : H < n := by
    rw [hn]
    have h1 : 1 ≤ 2 ^ K := pow_two_pos K
    have h2 : H + 1 ≤ (H + 1) * 2 ^ K :=
      Nat.le_mul_of_pos_right _ (pow_two_pos K)
    omega
  -- The cover puts `n` in some leaf; its certificate counts are `n`'s.
  obtain ⟨leaf, hleaf_mem, hleaf_coset⟩ := ref.covers n hnS hnH
  have hleaf_pref : pref n leaf.c = leaf.o := leaf.valid n hnS hleaf_coset
  -- `n` lies in the ξ-cylinder mod `2^(leaf.c+1)`, so forcing applies.
  have hcK : leaf.c + 1 ≤ K := hbound leaf hleaf_mem
  obtain ⟨q, hq⟩ := base_mem_cylinder w.nested hcK
  have hn_cyl : ∃ k, n = w.base (leaf.c + 1) + k * 2 ^ (leaf.c + 1) := by
    refine ⟨q + (H + 1) * 2 ^ (K - (leaf.c + 1)), ?_⟩
    rw [hn, hq]
    have hpow : 2 ^ K = 2 ^ (leaf.c + 1) * 2 ^ (K - (leaf.c + 1)) := by
      rw [← pow_add_nat, Nat.add_sub_cancel' hcK]
    rw [hpow]
    have hdist : (q + (H + 1) * 2 ^ (K - (leaf.c + 1))) * 2 ^ (leaf.c + 1)
        = q * 2 ^ (leaf.c + 1)
          + (H + 1) * (2 ^ (leaf.c + 1) * 2 ^ (K - (leaf.c + 1))) := by
      rw [Nat.add_mul, Nat.mul_assoc,
        Nat.mul_comm (2 ^ (K - (leaf.c + 1))) (2 ^ (leaf.c + 1))]
    omega
  have hw_pref : pref n leaf.c = w.oddCount leaf.c :=
    w.forcing n leaf.c hn_cyl
  -- Hence the leaf's odd count is ξ's, and the gaps contradict.
  have ho : leaf.o = w.oddCount leaf.c := by rw [← hleaf_pref, hw_pref]
  have hc_pos : 0 < leaf.c := by
    apply Nat.pos_of_ne_zero
    intro h
    have hg := leaf.gap_pos
    rw [h] at hg
    have h20 : (2 : Nat) ^ 0 = 1 := rfl
    rw [h20] at hg
    have h3 := pow_three_pos leaf.o
    omega
  have hgap_neg : 2 ^ leaf.c < 3 ^ w.oddCount leaf.c :=
    w.gap_neg leaf.c hc_pos
  rw [← ho] at hgap_neg
  exact Nat.lt_asymm leaf.gap_pos hgap_neg

/-- Corollary in audit form: one valid witness for a subclass `S` suffices —
no finite refinement cover of `S` exists, so a parent class containing `S`
as a subclass admits no finite refinement cover that restricts to `S`
(any cover of the parent whose leaves restrict to positive-gap leaves on
`S` would give a `FiniteRefinement S pref H`). The restriction step itself
is the audit's bookkeeping; the blocker is the theorem above. -/
theorem no_refinement_of_witness
    {S : Nat → Prop} {pref : Nat → Nat → Nat} {H : Nat}
    (w : LemmaBWitness S pref) (ref : FiniteRefinement S pref H) : False :=
  lemmaB_witness_blocks_finite_refinement w ⟨ref⟩

#print axioms lemmaB_witness_blocks_finite_refinement
#print axioms no_refinement_of_witness

end Collatz.LemmaB
