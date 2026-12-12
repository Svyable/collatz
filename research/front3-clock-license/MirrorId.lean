import Init
import Std.Tactic

/-! # T1 mirror identification: generic bridge lemmas (core-only Lean)

Upstream pinned at PrincipiaMathOrg/collatz-low-clocks commit
`11eed2df36508618af4ec2a3df933af752e8d6d2`. Definitions transcribed
from that commit (file:line in REPORT.md):

* `Up.shortcutStep`: upstream `if Even n then n / 2 else (3*n+1)/2`;
  transcribed in the equivalent `n % 2 = 0` form (`even_iff_mod`
  below is the `Even` unfolding `∃ r, n = r + r`).
* `Up.drops`: `TriplingOneFamilySparseRequests.drops`.
* `Up.liveRay` / `Up.sparse`: `liveRay` / `sparse`, with the fuel
  written `Nat.log2 s + 1` where upstream writes `Nat.size s`
  (equal for `s > 0`; that library identity is NOT reproved here —
  see REPORT.md, residual R1).
* `Up.rank`: `rank` at `K = 196609` (`9 * 196609 = 1769481`).
* `Up.Below`: `TriplingAgreementBelowWith` (note `W c < W B`).
* `Up.StepOn`: `OneFamilyResidual.StepOn` (note: no `S` parameter;
  `S` is fixed upstream, here parameterized by the ray table).

Mirror definitions transcribed from `research/t1-stepon-assembly/`
(`PaidGlue.lean` / `PaidMach.lean`): `step` (= `collatzStep` = `T`),
`dropsFrom` / `survives`, `rayHits` / `inS` over an abstract ray
table, `V`, `Below`, `StepOn`.

What is proved here (generic in the ray table):
`step_eq`, `drops_eq` (fuel off-by-one is exact), `survives_eq`,
`sparse_eq_inS` on the profile `c % 144 = 10`, `inS_profile` and
`sparse_profile`, `V_eq_rank`, `below_iff`, the landing implication
`stepOnMirror_imp_up`, the ancestor-search depth lemma
`search_imp_paidReaches`, and the Bool-level `test4` implication.

What is NOT proved here: that the concrete vendored table equals
upstream `paperRequests` (computational, exact tuple comparison —
REPORT.md), the `Nat.size` fuel identity (R1), and any Collatz or
Residual11 statement. No admitted goals, standard axioms only. -/

/-- Mirror shortcut step (`collatzStep` in PaidGlue, `T` in PaidMach). -/
def step (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

namespace Up

/-- Upstream `shortcutStep`, `Even` written in mod form. -/
def shortcutStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Upstream bounded descent test: checks `x, T x, …, T^f x`
(`f + 1` values). -/
def drops (n : Nat) : Nat → Nat → Bool
  | 0, x => decide (0 < x ∧ x < n)
  | f + 1, x => decide (0 < x ∧ x < n) || drops n f (shortcutStep x)

/-- Upstream ray membership test, fuel `Nat.log2 s + 1` for
upstream `Nat.size s` (see header). Ray tuple `(n, s, b, d)` =
(sourceBase, sourceStride, parentBase, parentStride). -/
def liveRay (r : Nat × Nat × Nat × Nat) (c : Nat) : Bool :=
  if 0 < r.2.2.2 ∧ r.2.2.1 ≤ c ∧ c % 144 = 10 then
    let t := (c - r.2.2.1) / r.2.2.2
    decide (r.2.2.1 + r.2.2.2 * t = c) &&
      !drops (r.1 + r.2.1 * t) (Nat.log2 (r.1 + r.2.1 * t) + 1)
        (r.1 + r.2.1 * t)
  else false

def sparse (rays : List (Nat × Nat × Nat × Nat)) (c : Nat) : Bool :=
  rays.any (fun r => liveRay r c)

/-- Upstream sparse rank at `K = 196609`. -/
def rank (rays : List (Nat × Nat × Nat × Nat)) (c : Nat) : Nat :=
  if sparse rays c = true then c else 9 * 196609 * c

/-- Upstream `TriplingAgreementBelowWith`: note `W c < W B`. -/
def Below (W : Nat → Nat) (P : Nat → Prop) (B : Nat) : Prop :=
  ∀ c, 0 < c → c % 9 = 1 → W c < W B → (P c ↔ P (9 * c - 1))

/-- Upstream `OneFamilyResidual.StepOn`, ray table explicit. -/
def StepOn (rays : List (Nat × Nat × Nat × Nat)) (R : Nat → Prop) :
    Prop :=
  ∀ P : Nat → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
    ∀ B, 0 < B → sparse rays B = true → R B →
      Below (rank rays) P B → (P B ↔ P (9 * B - 1))

/-- Upstream ancestor search (`TriplingShortAncestorResidual.search`). -/
def search (B : Nat) : Nat → Nat → Bool
  | 0, x => decide (0 < x ∧ 196609 * x ≤ B)
  | t + 1, x =>
      decide (0 < x ∧ 196609 * x ≤ B) || search B t (2 * x) ||
        (decide (x % 3 = 2) && search B t ((2 * x - 1) / 3))

end Up

namespace Mirror

/-- Mirror descent test: `dropsFrom k n x` checks `k` values
`x, T x, …, T^(k-1) x`. -/
def dropsFrom : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k + 1, n, x => (0 < x && x < n) || dropsFrom k n (step x)

def drops (n : Nat) : Bool := dropsFrom (Nat.log2 n + 2) n n

def survives (n : Nat) : Bool := !drops n

/-- Mirror ray hit: some `t ≤ c` with `c = b + d * t` and a
surviving source. No profile guard (cf. `Up.liveRay`). -/
def rayHits (r : Nat × Nat × Nat × Nat) (c : Nat) : Bool :=
  (List.range (c + 1)).any (fun t =>
    (c == r.2.2.1 + r.2.2.2 * t) && survives (r.1 + r.2.1 * t))

def inS (rays : List (Nat × Nat × Nat × Nat)) (c : Nat) : Bool :=
  rays.any (fun r => rayHits r c)

/-- Mirror sparse set as a predicate. -/
def S (rays : List (Nat × Nat × Nat × Nat)) (c : Nat) : Prop :=
  inS rays c = true

/- Mirror sparse rank (`PaidGlue.V`). Plain block comment:
   a doc comment cannot precede `open ... in`. -/
open Classical in
noncomputable def V (S : Nat → Prop) (c : Nat) : Nat :=
  if S c then c else 1769481 * c

/-- Mirror `TriplingAgreementBelowWith`: note `V c < B`. -/
def Below (V : Nat → Nat) (P : Nat → Prop) (B : Nat) : Prop :=
  ∀ c, 0 < c → c % 9 = 1 → V c < B → (P c ↔ P (9 * c - 1))

/-- Mirror `StepOn` (`PaidGlue.StepOn`). -/
def StepOn (S : Nat → Prop) (R : Nat → Prop) : Prop :=
  ∀ P : Nat → Prop, (∀ n, P n ↔ P (step n)) →
    ∀ B, 0 < B → S B → R B → Below (V S) P B → (P B ↔ P (9 * B - 1))

/-- Mirror iterate (`PaidMach.run`). -/
def run : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => run k (step n)

/-- Mirror paid-ancestor sweep at fixed depth 31 (`PaidMach.paidReaches`). -/
def paidReaches (B v : Nat) : Bool :=
  (List.range (B / 196609 + 1)).any (fun y =>
    (List.range 32).any (fun j =>
      (0 < y) && (196609 * y ≤ B) && (run j y == v)))

end Mirror

/-! ## Step and descent-test identification -/

theorem even_iff_mod (n : Nat) : (∃ r, n = r + r) ↔ n % 2 = 0 := by
  constructor
  · rintro ⟨r, rfl⟩
    omega
  · intro h
    exact ⟨n / 2, by omega⟩

theorem step_eq (n : Nat) : Up.shortcutStep n = step n := rfl

private theorem decide_and_eq (x n : Nat) :
    decide (0 < x ∧ x < n) = ((0 < x) && (x < n)) := by
  by_cases h1 : 0 < x <;> by_cases h2 : x < n <;> simp [h1, h2]

/-- The fuel off-by-one is exact: upstream `drops n f x` checks
`f + 1` values, mirror `dropsFrom (f + 1) n x` checks `f + 1`. -/
theorem drops_eq : ∀ (f n x : Nat),
    Up.drops n f x = Mirror.dropsFrom (f + 1) n x
  | 0, n, x => by
      show decide (0 < x ∧ x < n) = ((0 < x && x < n) || false)
      rw [decide_and_eq, Bool.or_false]
  | f + 1, n, x => by
      show (decide (0 < x ∧ x < n) || Up.drops n f (Up.shortcutStep x)) =
        ((0 < x && x < n) || Mirror.dropsFrom (f + 1) n (step x))
      rw [decide_and_eq, step_eq, drops_eq f n (step x)]

/-- Mirror `survives` is upstream non-drop at fuel `log2 n + 1`
(upstream fuel `Nat.size n`; see header residual R1). -/
theorem survives_eq (n : Nat) :
    Mirror.survives n = !Up.drops n (Nat.log2 n + 1) n := by
  unfold Mirror.survives Mirror.drops
  rw [drops_eq (Nat.log2 n + 1) n n]

/-! ## Sparse-set identification on the profile -/

private theorem rayHits_false_of_gt {r : Nat × Nat × Nat × Nat} {c : Nat}
    (h : c < r.2.2.1) : Mirror.rayHits r c = false := by
  unfold Mirror.rayHits
  rw [List.any_eq_false]
  intro t _
  show ¬((c == r.2.2.1 + r.2.2.2 * t) &&
    Mirror.survives (r.1 + r.2.1 * t)) = true
  cases hbeq : (c == r.2.2.1 + r.2.2.2 * t) with
  | false => simp
  | true =>
      exfalso
      have hct : c = r.2.2.1 + r.2.2.2 * t := beq_iff_eq.mp hbeq
      omega

private theorem liveRay_eq_rayHits {r : Nat × Nat × Nat × Nat} {c : Nat}
    (hd : 0 < r.2.2.2) (hc : c % 144 = 10) :
    Up.liveRay r c = Mirror.rayHits r c := by
  by_cases hb : r.2.2.1 ≤ c
  · have hguard : 0 < r.2.2.2 ∧ r.2.2.1 ≤ c ∧ c % 144 = 10 :=
      ⟨hd, hb, hc⟩
    generalize ht0 : (c - r.2.2.1) / r.2.2.2 = t0
    by_cases heq : r.2.2.1 + r.2.2.2 * t0 = c
    · have hhit : Mirror.rayHits r c =
          Mirror.survives (r.1 + r.2.1 * t0) := by
        apply Bool.eq_iff_iff.mpr
        constructor
        · intro h
          unfold Mirror.rayHits at h
          rw [List.any_eq_true] at h
          obtain ⟨t, _, h2⟩ := h
          simp only [Bool.and_eq_true, beq_iff_eq] at h2
          obtain ⟨hct, hsurv⟩ := h2
          have hsub : c - r.2.2.1 = r.2.2.2 * t := by omega
          have htt : t = t0 := by
            rw [← ht0, hsub]
            exact (Nat.mul_div_cancel_left t hd).symm
          rwa [htt] at hsurv
        · intro hsurv
          unfold Mirror.rayHits
          rw [List.any_eq_true]
          refine ⟨t0, List.mem_range.mpr (by
            have hle := Nat.div_le_self (c - r.2.2.1) r.2.2.2
            omega), ?_⟩
          simp only [Bool.and_eq_true, beq_iff_eq]
          exact ⟨heq.symm, hsurv⟩
      rw [hhit, survives_eq]
      unfold Up.liveRay
      simp [hguard, ht0, heq]
    · have hmiss : Mirror.rayHits r c = false := by
        unfold Mirror.rayHits
        rw [List.any_eq_false]
        intro t _
        show ¬((c == r.2.2.1 + r.2.2.2 * t) &&
          Mirror.survives (r.1 + r.2.1 * t)) = true
        cases hbeq : (c == r.2.2.1 + r.2.2.2 * t) with
        | false => simp
        | true =>
            have hct : c = r.2.2.1 + r.2.2.2 * t := beq_iff_eq.mp hbeq
            exfalso
            apply heq
            have hsub : c - r.2.2.1 = r.2.2.2 * t := by omega
            have htt : t = t0 := by
              rw [← ht0, hsub]
              exact (Nat.mul_div_cancel_left t hd).symm
            rw [htt] at hct
            exact hct.symm
      rw [hmiss]
      unfold Up.liveRay
      simp [hguard, ht0, heq]
  · have hguard : ¬ (0 < r.2.2.2 ∧ r.2.2.1 ≤ c ∧ c % 144 = 10) := by
      omega
    unfold Up.liveRay
    rw [ite_eq_right hguard]
    exact (rayHits_false_of_gt (by omega)).symm

/-- On the profile `c % 144 = 10`, upstream sparse membership and
mirror `inS` are the same Bool, for any ray table with positive
parent strides. Off-profile the mirror test has no guard; the
congruence hypotheses in `inS_profile` close that gap. -/
theorem sparse_eq_inS {rays : List (Nat × Nat × Nat × Nat)} {c : Nat}
    (hd : ∀ r ∈ rays, 0 < r.2.2.2) (hc : c % 144 = 10) :
    Up.sparse rays c = Mirror.inS rays c := by
  revert hd
  induction rays with
  | nil => intro _; rfl
  | cons r rest ih =>
      intro hd
      show (Up.liveRay r c || Up.sparse rest c) =
        (Mirror.rayHits r c || Mirror.inS rest c)
      rw [liveRay_eq_rayHits (hd r List.mem_cons_self) hc,
        ih (fun r' hr' => hd r' (List.mem_cons_of_mem r hr'))]

theorem sparse_profile {rays : List (Nat × Nat × Nat × Nat)} {c : Nat}
    (h : Up.sparse rays c = true) : c % 144 = 10 := by
  unfold Up.sparse at h
  rw [List.any_eq_true] at h
  obtain ⟨r, _, hr⟩ := h
  unfold Up.liveRay at hr
  split at hr
  · rename_i hg
    exact hg.2.2
  · contradiction

/-- With the table congruences (verified computationally for the
vendored table: every `b % 144 = 10`, `d % 144 = 0`), mirror
membership already forces the profile, so the guard in
`Up.liveRay` is redundant. -/
theorem inS_profile {rays : List (Nat × Nat × Nat × Nat)} {c : Nat}
    (hcong : ∀ r ∈ rays, r.2.2.1 % 144 = 10 ∧ r.2.2.2 % 144 = 0)
    (h : Mirror.inS rays c = true) : c % 144 = 10 := by
  unfold Mirror.inS at h
  rw [List.any_eq_true] at h
  obtain ⟨r, hr, hhit⟩ := h
  unfold Mirror.rayHits at hhit
  rw [List.any_eq_true] at hhit
  obtain ⟨t, _, h2⟩ := hhit
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  obtain ⟨hceq, _⟩ := h2
  obtain ⟨hb, hd⟩ := hcong r hr
  obtain ⟨b', hb'⟩ : ∃ b', r.2.2.1 = 10 + 144 * b' :=
    ⟨r.2.2.1 / 144, by omega⟩
  obtain ⟨d', hd'⟩ : ∃ d', r.2.2.2 = 144 * d' :=
    ⟨r.2.2.2 / 144, by omega⟩
  have hmul : r.2.2.2 * t = 144 * (d' * t) := by
    rw [hd', Nat.mul_assoc]
  generalize d' * t = u at hmul
  omega

/-! ## Rank, Below, and the landing implication -/

theorem V_eq_rank {rays : List (Nat × Nat × Nat × Nat)}
    (hS : ∀ c, Mirror.S rays c ↔ Up.sparse rays c = true) (c : Nat) :
    Mirror.V (Mirror.S rays) c = Up.rank rays c := by
  by_cases h : Mirror.S rays c
  · have h' : Up.sparse rays c = true := (hS c).mp h
    unfold Mirror.V Up.rank
    split <;> simp_all
  · have h' : ¬ Up.sparse rays c = true := fun hh => h ((hS c).mpr hh)
    unfold Mirror.V Up.rank
    split <;> simp_all <;> omega

/-- `Below` identification at a sparse parent: upstream
`W c < W B` is mirror `V c < B` once `W = V` pointwise and
`W B = B`. -/
theorem below_iff {W V : Nat → Nat} {P : Nat → Prop} {B : Nat}
    (hV : ∀ c, V c = W c) (hB : W B = B) :
    Up.Below W P B ↔ Mirror.Below V P B := by
  constructor
  · intro h c hc1 hc9 hlt
    exact h c hc1 hc9 (by
      have hWc : W c = V c := (hV c).symm
      rw [hWc, hB]
      exact hlt)
  · intro h c hc1 hc9 hlt
    refine h c hc1 hc9 ?_
    rw [hV c]
    rwa [hB] at hlt

/-- **Landing implication (generic).** Mirror `StepOn` for the
vendored-table sparse set implies upstream `StepOn`, given only
table positivity/congruences. Instantiation to the concrete table
needs the computational table identity (REPORT.md) and the
`Nat.size` fuel identity (residual R1). -/
theorem stepOnMirror_imp_up {rays : List (Nat × Nat × Nat × Nat)}
    {R : Nat → Prop}
    (hd : ∀ r ∈ rays, 0 < r.2.2.2)
    (hcong : ∀ r ∈ rays, r.2.2.1 % 144 = 10 ∧ r.2.2.2 % 144 = 0)
    (h : Mirror.StepOn (Mirror.S rays) R) :
    Up.StepOn rays R := by
  have hS : ∀ c, Mirror.S rays c ↔ Up.sparse rays c = true := by
    intro c
    constructor
    · intro hc
      have hprof : c % 144 = 10 := inS_profile hcong hc
      rw [sparse_eq_inS hd hprof]
      exact hc
    · intro hc
      have hprof : c % 144 = 10 := sparse_profile hc
      show Mirror.inS rays c = true
      rw [← sparse_eq_inS hd hprof]
      exact hc
  intro P hp B hB hSB hR below
  have hprof : B % 144 = 10 := sparse_profile hSB
  have hSB' : Mirror.S rays B := (hS B).mpr hSB
  have hbelow : Mirror.Below (Mirror.V (Mirror.S rays)) P B := by
    rw [← below_iff (W := Up.rank rays)
      (V := Mirror.V (Mirror.S rays)) (P := P) (B := B)
      (fun c => V_eq_rank hS c) (by simp [Up.rank, hSB])]
    exact below
  exact h P (fun n => by rw [← step_eq n]; exact hp n) B hB hSB' hR hbelow

/-! ## Ancestor-search depth and the `test4` implication -/

theorem run_succ_right : ∀ (j y : Nat),
    Mirror.run (j + 1) y = step (Mirror.run j y)
  | 0, _ => rfl
  | j + 1, y => by
      show Mirror.run (j + 1) (step y) = step (Mirror.run (j + 1) y)
      rw [run_succ_right j (step y)]
      rfl

private theorem step_two_mul (x : Nat) : step (2 * x) = x := by
  unfold step
  split <;> omega

private theorem step_odd_pred {x : Nat} (h : x % 3 = 2) :
    step ((2 * x - 1) / 3) = x := by
  unfold step
  by_cases hz : (2 * x - 1) / 3 % 2 = 0 <;> simp [hz] <;> omega

/-- Upstream search success gives a paid ancestor within the
search depth (the `→` half of upstream `search_iff`). -/
theorem search_imp_exists : ∀ (t B x : Nat),
    Up.search B t x = true →
    ∃ y j, 0 < y ∧ 196609 * y ≤ B ∧ j ≤ t ∧ Mirror.run j y = x
  | 0, B, x, h => by
      simp only [Up.search, decide_eq_true_eq] at h
      exact ⟨x, 0, h.1, h.2, Nat.le_refl 0, rfl⟩
  | t + 1, B, x, h => by
      simp only [Up.search, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at h
      rcases h with (h | h) | ⟨hphase, h⟩
      · exact ⟨x, 0, h.1, h.2, Nat.zero_le _, rfl⟩
      · obtain ⟨y, j, hy, hpaid, hj, hrun⟩ :=
          search_imp_exists t B (2 * x) h
        refine ⟨y, j + 1, hy, hpaid, by omega, ?_⟩
        rw [run_succ_right, hrun, step_two_mul]
      · obtain ⟨y, j, hy, hpaid, hj, hrun⟩ :=
          search_imp_exists t B ((2 * x - 1) / 3) h
        refine ⟨y, j + 1, hy, hpaid, by omega, ?_⟩
        rw [run_succ_right, hrun, step_odd_pred hphase]

/-- At depth `t ≤ 31`, upstream search success implies mirror
`paidReaches` (fixed depth 31). Contrapositive: mirror
`paidReaches = false` implies upstream `search = false` at every
depth `≤ 31`, in particular `log2 B + 1` when `B < 2^31`. -/
theorem search_imp_paidReaches {B t x : Nat} (ht : t ≤ 31)
    (h : Up.search B t x = true) :
    Mirror.paidReaches B x = true := by
  obtain ⟨y, j, hy, hpaid, hj, hrun⟩ := search_imp_exists t B x h
  unfold Mirror.paidReaches
  rw [List.any_eq_true]
  refine ⟨y, List.mem_range.mpr (by omega), ?_⟩
  rw [List.any_eq_true]
  refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
  simp [hy, hpaid, hrun]

/-- Bool-level `test4` implication. Mirror
`test4 B = improved || (fcB && sHi) || (sB && sHi)` at depth 31;
upstream `test4 k = extended || fullPair` at depth `log2 B + 1`
(`pairSearch` at clock `≤ log2 B + 1` is absorbed by `fullPair`).
Given component equality for `fc`/`bank` (definitional, REPORT.md)
and depth monotonicity `s' → s` (`search_imp_paidReaches`), mirror
`test4 = false` implies upstream `test4 = false`. -/
theorem test4_mirror_false_imp_up
    {fcB fcHi bkB bkHi sB sHi sB' sHi' : Bool}
    (hB : sB' = true → sB = true) (hHi : sHi' = true → sHi = true)
    (h : (((fcB || bkB) && (fcHi || bkHi)) || (fcB && sHi) ||
      (sB && sHi)) = false) :
    ((((fcB || bkB) && (fcHi || bkHi)) || (fcB && sHi')) ||
      (sB' && sHi')) = false := by
  cases fcB <;> cases fcHi <;> cases bkB <;> cases bkHi <;>
    cases sB <;> cases sHi <;> cases sB' <;> cases sHi' <;>
    simp_all

#print axioms step_eq
#print axioms drops_eq
#print axioms survives_eq
#print axioms sparse_eq_inS
#print axioms inS_profile
#print axioms V_eq_rank
#print axioms below_iff
#print axioms stepOnMirror_imp_up
#print axioms search_imp_paidReaches
#print axioms test4_mirror_false_imp_up
