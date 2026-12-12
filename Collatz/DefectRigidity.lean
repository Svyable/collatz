import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Trimmed imports (deliberate): the full `Mathlib` umbrella cannot be
loaded inside one ~2h uptime window under the current VM contention, so
this file imports only the modules its lemmas and tactics need. -/

/-! # Defect rigidity and birth-energy reduction (Backward Method 13)

Lean certification of the combinatorial core of
`research/DEFECT-RIGIDITY-QUANTITATIVE.md` (Svyable/collatz PR #26,
branch `research/defect-geometry-20261210`, commit `e6b9d69`).

Setup: `T` is the shortcut Collatz map; a *label* is `p : ℕ → Bool`
invariant under `T`, i.e. `p (2n) = p n` and `p (2n+1) = p (3n+2)`
for `n ≥ 1`. The termination indicator is one such label.
`bdef p n` is `1` iff `p n ≠ p (n+1)`; `V k` (`varLevel`) counts the
nonzero boundary defects on dyadic level `k`; `Z k` (`birthLevel`)
counts the defect births `β(n) = 1` iff `p n = p (n+1) ≠ p (3n+2)`.

## Certified here

* (a) The local subdivision identity
  `bdef p (2n) + bdef p (2n+1) = bdef p n + 2 * bbirth p n`
  (`local_identity`), by an 8-case check on the three labels.
* (b) Exact conservation `V (k+1) = V k + 2 * Z k` (`conservation`),
  hence `V k = 2 * ∑ j < k, Z j` (`varLevel_eq_two_mul_sum_birth`)
  and monotonicity (`varLevel_mono`).
* (c) The harmonic comparison: the weighted variation energy
  `∑ i ≤ N, V i / i²` is at most four times the birth energy
  `∑ k < N, Z k / (k+1)` (`varEnergy_le_four_mul_birthEnergy`),
  proved by induction with the potential
  `E_N + 4/(N+1) * C_N ≤ 4 * S_N` (`varEnergy_add_le`), where
  `C_N = ∑ k < N, Z k`. The induction step is the coefficient
  inequality `2/(N+1)² + 4/(N+2) ≤ 4/(N+1)` (`key_coeff_le`).
* (d) The conditional reduction: under the rigidity lower bound
  (the limsup theorem of PR #26 §3, stated here as an explicit
  hypothesis `RigidityLowerBound` — its Lean proof is the open
  formalization target; written proof in PR #26 §2–3),
  bounded birth energy forces the label constant
  (`const_of_birthEnergy_bounded`), and for the termination
  indicator this is exactly Collatz
  (`collatz_iff_birthEnergy_bounded`).

## NOT certified here

* The rigidity lower bound itself (`limsup V k / k ≥ |J| / 14`):
  it is a hypothesis, never asserted as a theorem.
* Any upper bound on the birth energy: `B(p) < ∞` for the
  termination indicator is equivalent to Collatz given (d), so no
  such bound is claimed. The energy-inequality attack and its exact
  obstruction are in `research/BACKWARD-M13-ENERGY.md`.
-/

namespace DefectRigidity

/-- Boundary defect indicator: `1` iff `p n ≠ p (n+1)`. -/
def bdef (p : ℕ → Bool) (n : ℕ) : ℕ := if p n = p (n + 1) then 0 else 1

/-- Defect birth indicator: `1` iff `p n = p (n+1) ≠ p (3n+2)`. -/
def bbirth (p : ℕ → Bool) (n : ℕ) : ℕ :=
  if p n = p (n + 1) ∧ p (n + 1) ≠ p (3 * n + 2) then 1 else 0

/-- Invariance of a label under the shortcut Collatz map. -/
structure Invariant (p : ℕ → Bool) : Prop where
  even : ∀ n, 1 ≤ n → p (2 * n) = p n
  odd : ∀ n, 1 ≤ n → p (2 * n + 1) = p (3 * n + 2)

/-- `V k`: number of nonzero boundary defects on dyadic level `k`. -/
def varLevel (p : ℕ → Bool) (k : ℕ) : ℕ :=
  ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), bdef p n

/-- `Z k`: number of defect births on dyadic level `k`. -/
def birthLevel (p : ℕ → Bool) (k : ℕ) : ℕ :=
  ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), bbirth p n

variable {p : ℕ → Bool}

/-- (a) Local subdivision identity: a parent edge with opposite labels
produces exactly one nonzero child; an equal-label parent produces
zero or two, the latter exactly on a birth. -/
theorem local_identity (hp : Invariant p) {n : ℕ} (hn : 1 ≤ n) :
    bdef p (2 * n) + bdef p (2 * n + 1) = bdef p n + 2 * bbirth p n := by
  have h2n : p (2 * n) = p n := hp.even n hn
  have h2n1 : p (2 * n + 1) = p (3 * n + 2) := hp.odd n hn
  have h2n2 : p (2 * n + 2) = p (n + 1) := by
    have h := hp.even (n + 1) (by omega)
    rwa [show 2 * (n + 1) = 2 * n + 2 by omega] at h
  unfold bdef bbirth
  cases hn0 : p n <;> cases hn1 : p (n + 1) <;> cases h32 : p (3 * n + 2) <;>
    simp [h2n, h2n1, h2n2, hn0, hn1, h32]

/-- Even/odd split of a dyadic interval sum. -/
theorem sum_Ico_two_mul (f : ℕ → ℕ) : ∀ a b : ℕ, a ≤ b →
    ∑ n ∈ Finset.Ico (2 * a) (2 * b), f n
      = ∑ n ∈ Finset.Ico a b, (f (2 * n) + f (2 * n + 1)) := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have e : 2 * (b + 1) = (2 * b + 1) + 1 := by omega
    rw [e, Finset.sum_Ico_succ_top (by omega : 2 * a ≤ 2 * b + 1),
      Finset.sum_Ico_succ_top (by omega : 2 * a ≤ 2 * b),
      Finset.sum_Ico_succ_top hab, ih]
    omega

/-- (b) Exact conservation: variation grows exactly by twice the births. -/
theorem conservation (hp : Invariant p) (k : ℕ) :
    varLevel p (k + 1) = varLevel p k + 2 * birthLevel p k := by
  have h1 : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
  have h2 : (2 : ℕ) ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
  have hle : 2 ^ k ≤ 2 ^ (k + 1) := by
    have hpos : 0 < 2 ^ k := by positivity
    rw [pow_succ']
    omega
  unfold varLevel birthLevel
  rw [h1, h2, sum_Ico_two_mul (bdef p) _ _ hle]
  have hlocal : ∀ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
      bdef p (2 * n) + bdef p (2 * n + 1) = bdef p n + 2 * bbirth p n := by
    intro n hn
    apply local_identity hp
    have hmem := (Finset.mem_Ico.mp hn).1
    have h2k : 1 ≤ 2 ^ k := by
      have hpos : 0 < 2 ^ k := by positivity
      omega
    omega
  rw [Finset.sum_congr rfl hlocal, Finset.sum_add_distrib, ← Finset.mul_sum, ← h1]

/-- (b) Cumulative births: variation is twice the total births so far.
`V 0 = 0` because `d 1 = 0` (doubling law). -/
theorem varLevel_eq_two_mul_sum_birth (hp : Invariant p) (k : ℕ) :
    varLevel p k = 2 * ∑ j ∈ Finset.range k, birthLevel p j := by
  induction k with
  | zero =>
    have hV0 : varLevel p 0 = 0 := by
      unfold varLevel
      rw [show (2 : ℕ) ^ 0 = 1 by rfl, show (2 : ℕ) ^ 1 = 2 by rfl]
      rw [show (2 : ℕ) = 1 + 1 by rfl,
        Finset.sum_Ico_succ_top (le_refl 1),
        Finset.Ico_self, Finset.sum_empty]
      simp only [zero_add]
      have h21 : p 2 = p 1 := hp.even 1 le_rfl
      unfold bdef
      rw [ite_eq_left h21.symm]
    simp [hV0]
  | succ k ih =>
    rw [conservation hp k, ih, Finset.sum_range_succ]
    ring

/-- (b) Variation is nondecreasing. -/
theorem varLevel_mono_succ (hp : Invariant p) (k : ℕ) :
    varLevel p k ≤ varLevel p (k + 1) := by
  rw [conservation hp k]
  omega

theorem varLevel_mono (hp : Invariant p) {k l : ℕ} (h : k ≤ l) :
    varLevel p k ≤ varLevel p l := by
  induction h with
  | refl => exact le_refl _
  | step h ih => exact le_trans ih (varLevel_mono_succ hp _)

/-- Partial birth energy `∑ k < N, Z k / (k+1)`. -/
noncomputable def birthEnergyPartial (p : ℕ → Bool) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, (birthLevel p k : ℝ) / (k + 1)

/-- Partial weighted variation energy `∑ 1 ≤ i ≤ N, V i / i²`. -/
noncomputable def varEnergyPartial (p : ℕ → Bool) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico 1 (N + 1), (varLevel p i : ℝ) / (i : ℝ) ^ 2

/-- Total births below level `N`, as a real. -/
noncomputable def birthTotal (p : ℕ → Bool) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, (birthLevel p k : ℝ)

/-- (c) The coefficient inequality driving the potential induction:
`2/(N+1)² + 4/(N+2) ≤ 4/(N+1)`, i.e. `2(N+2) + 4(N+1)² ≤ 4(N+1)(N+2)`. -/
theorem key_coeff_le (N : ℕ) :
    (2 : ℝ) / ((N : ℝ) + 1) ^ 2 + 4 / (((N : ℝ) + 1) + 1) ≤ 4 / ((N : ℝ) + 1) := by
  have hN : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have h1 : ((N : ℝ) + 1) ≠ 0 := ne_of_gt (by positivity)
  have h2 : (((N : ℝ) + 1) + 1) ≠ 0 := ne_of_gt (by positivity)
  have h3 : ((N : ℝ) + 1) ^ 2 ≠ 0 := pow_ne_zero 2 h1
  rw [le_div_iff₀ (show (0 : ℝ) < (N : ℝ) + 1 by positivity)]
  field_simp
  nlinarith [hN]

/-- (c) One induction step for the potential, as a standalone real
inequality: if `E + 4/(N+1) * C ≤ 4 * S` then the same holds at `N+1`
after adding the new variation term `2(C+Z)/(N+1)²`. -/
theorem potential_step {E S C Z : ℝ} (N : ℕ) (hC : 0 ≤ C) (hZ : 0 ≤ Z)
    (hkey : (2 : ℝ) / ((N : ℝ) + 1) ^ 2 + 4 / (((N : ℝ) + 1) + 1)
      ≤ 4 / ((N : ℝ) + 1))
    (ih : E + 4 / ((N : ℝ) + 1) * C ≤ 4 * S) :
    E + 2 * (C + Z) / ((N : ℝ) + 1) ^ 2 + 4 / (((N : ℝ) + 1) + 1) * (C + Z)
      ≤ 4 * (S + Z / ((N : ℝ) + 1)) := by
  have h1 : (C + Z) * ((2 : ℝ) / ((N : ℝ) + 1) ^ 2 + 4 / (((N : ℝ) + 1) + 1))
      ≤ (C + Z) * (4 / ((N : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left hkey (by linarith)
  have h2 : 2 * (C + Z) / ((N : ℝ) + 1) ^ 2 + 4 / (((N : ℝ) + 1) + 1) * (C + Z)
      = (C + Z) * ((2 : ℝ) / ((N : ℝ) + 1) ^ 2 + 4 / (((N : ℝ) + 1) + 1)) := by
    ring
  have h3 : (C + Z) * (4 / ((N : ℝ) + 1))
      = 4 / ((N : ℝ) + 1) * C + 4 * (Z / ((N : ℝ) + 1)) := by
    ring
  linarith [ih, h1, h2, h3]

/-- (c) Potential form of the harmonic comparison, by induction on `N`. -/
theorem varEnergy_add_le (hp : Invariant p) (N : ℕ) :
    varEnergyPartial p N + 4 / ((N : ℝ) + 1) * birthTotal p N
      ≤ 4 * birthEnergyPartial p N := by
  induction N with
  | zero => simp [varEnergyPartial, birthEnergyPartial, birthTotal]
  | succ N ih =>
    have hE : varEnergyPartial p (N + 1)
        = varEnergyPartial p N + (varLevel p (N + 1) : ℝ) / (((N + 1 : ℕ) : ℝ)) ^ 2 := by
      unfold varEnergyPartial
      rw [Finset.sum_Ico_succ_top (show (1 : ℕ) ≤ N + 1 by omega)]
    have hS : birthEnergyPartial p (N + 1)
        = birthEnergyPartial p N + (birthLevel p N : ℝ) / ((N : ℝ) + 1) := by
      unfold birthEnergyPartial
      rw [Finset.sum_range_succ]
    have hC : birthTotal p (N + 1)
        = birthTotal p N + (birthLevel p N : ℝ) := by
      unfold birthTotal
      rw [Finset.sum_range_succ]
    have hV : (varLevel p (N + 1) : ℝ)
        = 2 * (birthTotal p N + (birthLevel p N : ℝ)) := by
      have hVnat : varLevel p (N + 1)
          = 2 * (∑ k ∈ Finset.range N, birthLevel p k + birthLevel p N) := by
        rw [varLevel_eq_two_mul_sum_birth hp (N + 1), Finset.sum_range_succ]
      unfold birthTotal
      exact_mod_cast hVnat
    have hCnn : (0 : ℝ) ≤ birthTotal p N := by
      unfold birthTotal
      apply Finset.sum_nonneg
      intro k _
      positivity
    have hZnn : (0 : ℝ) ≤ (birthLevel p N : ℝ) := by positivity
    rw [hE, hS, hC, hV]
    push_cast
    exact potential_step N hCnn hZnn (key_coeff_le N) ih

/-- (c) Harmonic comparison: weighted variation energy is at most four
times the birth energy. -/
theorem varEnergy_le_four_mul_birthEnergy (hp : Invariant p) (N : ℕ) :
    varEnergyPartial p N ≤ 4 * birthEnergyPartial p N := by
  have h := varEnergy_add_le hp N
  have hnn : (0 : ℝ) ≤ 4 / ((N : ℝ) + 1) * birthTotal p N := by
    apply mul_nonneg (by positivity)
    unfold birthTotal
    apply Finset.sum_nonneg
    intro k _
    positivity
  linarith

/-- (c) One dyadic block `[k, 2k)` of the variation energy is at least
`1/112` when `V k ≥ k/28`. -/
theorem block_lower (hp : Invariant p) {k : ℕ} (hk : 1 ≤ k)
    (hV : (k : ℝ) ≤ 28 * (varLevel p k : ℝ)) :
    (1 : ℝ) / 112
      ≤ ∑ i ∈ Finset.Ico k (2 * k), (varLevel p i : ℝ) / (i : ℝ) ^ 2 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hterm : ∀ i ∈ Finset.Ico k (2 * k),
      (varLevel p k : ℝ) / (2 * (k : ℝ)) ^ 2
        ≤ (varLevel p i : ℝ) / (i : ℝ) ^ 2 := by
    intro i hi
    have hi1 : k ≤ i := (Finset.mem_Ico.mp hi).1
    have hi2 : i < 2 * k := (Finset.mem_Ico.mp hi).2
    have hVmono : (varLevel p k : ℝ) ≤ (varLevel p i : ℝ) := by
      exact_mod_cast varLevel_mono hp hi1
    have hVinn : (0 : ℝ) ≤ (varLevel p i : ℝ) := by positivity
    have hipos : (0 : ℝ) < (i : ℝ) := by
      have hi0 : 0 < i := by omega
      exact_mod_cast hi0
    have hi2k : (i : ℝ) ≤ 2 * (k : ℝ) := by
      have hii : i ≤ 2 * k := by omega
      exact_mod_cast hii
    have hsq : (i : ℝ) ^ 2 ≤ (2 * (k : ℝ)) ^ 2 := by
      nlinarith [hi2k, hipos, hkpos]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (2 * (k : ℝ)) ^ 2)
      (by positivity : (0 : ℝ) < (i : ℝ) ^ 2)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hVmono) (sq_nonneg (i : ℝ)),
      mul_nonneg hVinn (sub_nonneg.mpr hsq)]
  calc (1 : ℝ) / 112
      ≤ (varLevel p k : ℝ) / (4 * (k : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 112)
          (by positivity : (0 : ℝ) < 4 * (k : ℝ))]
        nlinarith [hV]
    _ = (k : ℝ) * ((varLevel p k : ℝ) / (2 * (k : ℝ)) ^ 2) := by
        have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
        have h4k : (4 : ℝ) * (k : ℝ) ≠ 0 := ne_of_gt (by positivity)
        have h2k2 : (2 * (k : ℝ)) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (ne_of_gt (by positivity))
        field_simp
        ring
    _ = ∑ _i ∈ Finset.Ico k (2 * k),
          (varLevel p k : ℝ) / (2 * (k : ℝ)) ^ 2 := by
        rw [Finset.sum_const, Nat.card_Ico, show 2 * k - k = k by omega,
          nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.Ico k (2 * k), (varLevel p i : ℝ) / (i : ℝ) ^ 2 :=
        Finset.sum_le_sum hterm

/-- The rigidity lower bound, as an explicit hypothesis (PR #26 §3):
infinitely many levels carry `V k ≥ k/28`. NOT proved here. -/
def RigidityLowerBound (p : ℕ → Bool) : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ 1 ≤ k ∧ (k : ℝ) ≤ 28 * (varLevel p k : ℝ)

/-- (d) Under the rigidity lower bound, the variation energy is
unbounded: arbitrarily many disjoint `1/112` blocks. -/
theorem varEnergy_unbounded (hp : Invariant p) (hrig : RigidityLowerBound p) :
    ∀ m : ℕ, ∃ N : ℕ, (m : ℝ) / 112 ≤ varEnergyPartial p N := by
  intro m
  induction m with
  | zero => exact ⟨0, by simp [varEnergyPartial]⟩
  | succ m ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨k, hkN, hk1, hkV⟩ := hrig (N + 1)
    refine ⟨2 * k, ?_⟩
    have hsplit : varEnergyPartial p N
          + ∑ i ∈ Finset.Ico k (2 * k), (varLevel p i : ℝ) / (i : ℝ) ^ 2
          ≤ varEnergyPartial p (2 * k) := by
      unfold varEnergyPartial
      have hdisj : Disjoint (Finset.Ico 1 (N + 1)) (Finset.Ico k (2 * k)) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        rw [Finset.mem_Ico] at hi1 hi2
        omega
      have hunion : Finset.Ico 1 (N + 1) ∪ Finset.Ico k (2 * k)
          ⊆ Finset.Ico 1 (2 * k + 1) := by
        intro i hi
        rcases Finset.mem_union.mp hi with h | h
        · rw [Finset.mem_Ico] at h ⊢
          omega
        · rw [Finset.mem_Ico] at h ⊢
          omega
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hunion
        (f := fun i => (varLevel p i : ℝ) / (i : ℝ) ^ 2)
        (fun i _ _ => by positivity)
      rwa [Finset.sum_union hdisj] at hle
    have hblock := block_lower hp hk1 hkV
    have hcast : ((m + 1 : ℕ) : ℝ) / 112 = (m : ℝ) / 112 + 1 / 112 := by
      push_cast
      ring
    rw [hcast]
    linarith [hsplit, hblock, hN]

/-- (d) Bounded birth energy plus rigidity forces the label constant. -/
theorem const_of_birthEnergy_bounded (hp : Invariant p)
    (hrig : (∃ a b, p a ≠ p b) → RigidityLowerBound p)
    (hB : ∃ C : ℝ, ∀ N : ℕ, birthEnergyPartial p N ≤ C) :
    ∀ a b : ℕ, p a = p b := by
  by_contra hcon
  push Not at hcon
  obtain ⟨C, hC⟩ := hB
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * C * 112)
  have hm112 : 4 * C < (m : ℝ) / 112 := by
    have hlt : (4 * C * 112 : ℝ) < m := by exact_mod_cast hm
    linarith
  obtain ⟨N, hN⟩ := varEnergy_unbounded hp (hrig hcon) m
  have hcomp := varEnergy_le_four_mul_birthEnergy hp N
  have hCN := hC N
  linarith

/-- Shortcut Collatz map. -/
def collT (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `n` reaches `1` under iteration of `collT`. -/
def reachesOne (n : ℕ) : Prop := ∃ t : ℕ, collT^[t] n = 1

open Classical in
/-- Termination indicator: `true` iff `n` reaches `1`. -/
noncomputable def termInd (n : ℕ) : Bool := if reachesOne n then true else false

theorem reachesOne_of_collT {n : ℕ} (h : reachesOne (collT n)) : reachesOne n := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩

theorem reachesOne_collT {n : ℕ} (h : reachesOne n) : reachesOne (collT n) := by
  obtain ⟨t, ht⟩ := h
  cases t with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at ht
    subst ht
    exact ⟨1, by decide⟩
  | succ t =>
    exact ⟨t, by rwa [Function.iterate_succ_apply] at ht⟩

/-- The termination indicator is invariant. -/
theorem termInd_invariant : Invariant termInd := by
  constructor
  · intro n hn
    have hcoll : collT (2 * n) = n := by
      unfold collT
      rw [ite_eq_left (by omega : (2 * n) % 2 = 0)]
      omega
    have hiff : reachesOne (2 * n) ↔ reachesOne n := by
      constructor
      · intro h
        obtain ⟨t, ht⟩ := h
        cases t with
        | zero =>
          simp only [Function.iterate_zero, id_eq] at ht
          omega
        | succ t =>
          exact ⟨t, by rwa [Function.iterate_succ_apply, hcoll] at ht⟩
      · intro h
        exact reachesOne_of_collT (by rwa [hcoll])
    unfold termInd
    by_cases h2 : reachesOne (2 * n) <;> by_cases h1 : reachesOne n
    · simp [h2, h1]
    · exact absurd (hiff.mp h2) h1
    · exact absurd (hiff.mpr h1) h2
    · simp [h2, h1]
  · intro n hn
    have hcoll : collT (2 * n + 1) = 3 * n + 2 := by
      unfold collT
      rw [ite_eq_right (by omega : ¬ (2 * n + 1) % 2 = 0)]
      omega
    have hiff : reachesOne (2 * n + 1) ↔ reachesOne (3 * n + 2) := by
      constructor
      · intro h
        obtain ⟨t, ht⟩ := h
        cases t with
        | zero =>
          simp only [Function.iterate_zero, id_eq] at ht
          omega
        | succ t =>
          exact ⟨t, by rwa [Function.iterate_succ_apply, hcoll] at ht⟩
      · intro h
        exact reachesOne_of_collT (by rwa [hcoll])
    unfold termInd
    by_cases h2 : reachesOne (2 * n + 1) <;> by_cases h1 : reachesOne (3 * n + 2)
    · simp [h2, h1]
    · exact absurd (hiff.mp h2) h1
    · exact absurd (hiff.mpr h1) h2
    · simp [h2, h1]

/-- (d) For the termination indicator, Collatz is equivalent to bounded
(hence finite) birth energy — conditional on the rigidity lower bound,
which is the one unproved hypothesis. -/
theorem collatz_iff_birthEnergy_bounded
    (hrig : (∃ a b, termInd a ≠ termInd b) → RigidityLowerBound termInd) :
    (∀ n : ℕ, 1 ≤ n → reachesOne n)
      ↔ ∃ C : ℝ, ∀ N : ℕ, birthEnergyPartial termInd N ≤ C := by
  constructor
  · intro hcoll
    refine ⟨0, fun N => ?_⟩
    have hsum : birthEnergyPartial termInd N = 0 := by
      unfold birthEnergyPartial
      apply Finset.sum_eq_zero
      intro k _
      have hZ : birthLevel termInd k = 0 := by
        apply Finset.sum_eq_zero
        intro n hn
        have hn1 : 1 ≤ n := by
          have hpos : (0 : ℕ) < 2 ^ k := by positivity
          have hmem := (Finset.mem_Ico.mp hn).1
          omega
        have e1 : termInd n = true := by
          unfold termInd
          rw [ite_eq_left (hcoll n hn1)]
        have e2 : termInd (n + 1) = true := by
          unfold termInd
          rw [ite_eq_left (hcoll (n + 1) (by omega))]
        have e3 : termInd (3 * n + 2) = true := by
          unfold termInd
          rw [ite_eq_left (hcoll (3 * n + 2) (by omega))]
        unfold bbirth
        simp [e1, e2, e3]
      simp [hZ]
    simp [hsum]
  · intro hB
    have hconst := const_of_birthEnergy_bounded termInd_invariant hrig hB
    intro n hn
    have h1 : termInd 1 = true := by
      unfold termInd
      rw [ite_eq_left ⟨0, rfl⟩]
    have hEq : termInd n = termInd 1 := hconst n 1
    rw [h1] at hEq
    by_cases hr : reachesOne n
    · exact hr
    · exfalso
      unfold termInd at hEq
      rw [ite_eq_right hr] at hEq
      exact Bool.false_ne_true hEq

#print axioms DefectRigidity.conservation
#print axioms DefectRigidity.varLevel_eq_two_mul_sum_birth
#print axioms DefectRigidity.varEnergy_le_four_mul_birthEnergy
#print axioms DefectRigidity.const_of_birthEnergy_bounded
#print axioms DefectRigidity.collatz_iff_birthEnergy_bounded

end DefectRigidity
