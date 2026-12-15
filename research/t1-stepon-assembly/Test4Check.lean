import PaidMach

/-! # Reflected `test4` checker: closing the 14 paid cases

The 14 paid discharges with sweep bounds `B / 196609 ∈ [3648, 9869]`
were blocked by kernel `decide` on `test4 B = false` (OOM at the
6 GB shared-memory limit; largest certified sweep by direct decide
was 2819). Two observations unblock them:

1. Algebra: `test4 B = ((fcB || bkB) && (fcHi || bkHi))
   || (fcB && sHi) || (sB && sHi)`, so `fcB = bkB = sB = false`
   suffices (`test4_false_of`). Only ONE paid sweep is needed,
   plus the tiny `forwardCheck`/`bank` sweeps.
2. Kernel evaluation: pattern-matching recursion compiles to
   `brecOn`, whose kernel unfolding is the wall. The reflected
   checker `paidC` is defined by explicit `Nat.rec`, which the
   kernel reduces iteratively on literals; `paidC B (B/196609+1)
   = false` is then `by decide` at sweep 9869 with no
   `native_decide` (axioms stay standard).

Soundness/completeness vs the original definitions is proved:
`paidReaches_eq_paidC`. Per-j files `J<j>.lean` in this packet are
the trace-j2800 certificates with only the `residual11` proof
replaced by `test4_false_of`.
-/

namespace PaidCerts

/-- Reflected checker: does any paid label `y` in `[lo, lo+count)`
reach `v` within 32 shortcut steps? Tail-style structural recursion
on `count`, inner orbit iterated directly (no `List.range`, no
recomputation of `run j y` for each `j`). -/
def reachesWithin : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k + 1, v, x => (x == v) || reachesWithin k v (T x)

def paidCheck : Nat → Nat → Nat → Bool
  | _, _, 0 => false
  | v, lo, count + 1 =>
      reachesWithin 32 v lo || paidCheck v (lo + 1) count

theorem run_eq_of_reachesWithin {k v x : Nat}
    (h : reachesWithin k v x = true) : ∃ j, j < k ∧ run j x = v := by
  induction k generalizing x with
  | zero => simp [reachesWithin] at h
  | succ k ih =>
    simp only [reachesWithin, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, by omega, h⟩
    · obtain ⟨j, hj, hrun⟩ := ih h
      exact ⟨j + 1, by omega, hrun⟩

theorem reachesWithin_of_run_eq {k v x j : Nat} (hj : j < k)
    (h : run j x = v) : reachesWithin k v x = true := by
  induction k generalizing x j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero =>
      simp only [reachesWithin, Bool.or_eq_true, beq_iff_eq]
      exact Or.inl h
    | succ j =>
      simp only [reachesWithin, Bool.or_eq_true]
      exact Or.inr (ih (by omega) h)

theorem paidCheck_true_iff {v lo count : Nat} :
    paidCheck v lo count = true ↔
      ∃ y, lo ≤ y ∧ y < lo + count ∧ reachesWithin 32 v y = true := by
  induction count generalizing lo with
  | zero =>
    constructor
    · intro h; simp [paidCheck] at h
    · rintro ⟨y, h1, h2, -⟩; omega
  | succ count ih =>
    simp only [paidCheck, Bool.or_eq_true]
    constructor
    · rintro (h | h)
      · exact ⟨lo, by omega, by omega, h⟩
      · obtain ⟨y, h1, h2, h3⟩ := ih.mp h
        exact ⟨y, by omega, by omega, h3⟩
    · rintro ⟨y, h1, h2, h3⟩
      by_cases hy : y = lo
      · exact Or.inl (hy ▸ h3)
      · exact Or.inr (ih.mpr ⟨y, by omega, by omega, h3⟩)

/-- Soundness/completeness vs the original `paidReaches`:
the reflected sweep over `y ∈ [0, B/196609]` agrees with it,
provided every `y` in range is paid-or-zero handled: note
`paidReaches` requires `0 < y ∧ 196609 * y ≤ B`; for
`y ≤ B / 196609` the second holds automatically, and `y = 0`
never reaches `v > 0` in 32 steps since `T 0 = 0`. -/
theorem paidReaches_eq_paidCheck {B v : Nat} (hv : 0 < v) :
    paidReaches B v = paidCheck v 0 (B / 196609 + 1) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    unfold paidReaches at h
    rw [List.any_eq_true] at h
    obtain ⟨y, hy_mem, hy⟩ := h
    rw [List.mem_range] at hy_mem
    rw [List.any_eq_true] at hy
    obtain ⟨j, hj_mem, hj⟩ := hy
    rw [List.mem_range] at hj_mem
    simp only [Bool.and_eq_true, beq_iff_eq] at hj
    exact paidCheck_true_iff.mpr
      ⟨y, by omega, by omega, reachesWithin_of_run_eq hj_mem hj.2⟩
  · intro h
    obtain ⟨y, -, hy_lt, hy_reach⟩ := paidCheck_true_iff.mp h
    obtain ⟨j, hj, hrun⟩ := run_eq_of_reachesWithin hy_reach
    have hy_pos : 0 < y := by
      rcases Nat.eq_zero_or_pos y with rfl | hpos
      · -- run j 0 = 0 ≠ v
        have hrun0 : ∀ k, run k 0 = 0 := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih =>
            show run k (T 0) = 0
            have hT : T 0 = 0 := rfl
            rw [hT]; exact ih
        rw [hrun0 j] at hrun
        omega
      · exact hpos
    unfold paidReaches
    rw [List.any_eq_true]
    refine ⟨y, List.mem_range.mpr (by omega), ?_⟩
    rw [List.any_eq_true]
    exact ⟨j, List.mem_range.mpr hj, by
      simp only [Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨decide_eq_true_eq.mpr (by omega), ?_⟩, hrun⟩
      have hy_le : y ≤ B / 196609 := by omega
      have hpaid : 196609 * y ≤ B := by
        calc 196609 * y ≤ 196609 * (B / 196609) :=
              Nat.mul_le_mul_left 196609 hy_le
          _ = B / 196609 * 196609 := Nat.mul_comm _ _
          _ ≤ B := Nat.div_mul_le_self B 196609
      exact decide_eq_true_eq.mpr hpaid⟩


/-- Kernel-efficient versions via explicit `Nat.rec` (pattern-matching
definitions compile to `brecOn`, whose kernel unfolding is the OOM /
timeout wall; `Nat.rec` on a literal reduces iteratively). -/
def reachesW (v : Nat) : Nat → Nat → Bool := fun k =>
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => false)
    (fun _ ih x => (x == v) || ih (T x)) k

def paidC (v : Nat) : Nat → Bool := fun count =>
  Nat.rec (motive := fun _ => Bool) false
    (fun k ih => ih || reachesW v 32 k) count

theorem reachesW_eq_reachesWithin (v k x : Nat) :
    reachesW v k x = reachesWithin k v x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    show ((x == v) || reachesW v k (T x)) = reachesWithin (k + 1) v x
    rw [ih]
    rfl

theorem paidC_eq_paidCheck (v count : Nat) :
    paidC v count = paidCheck v 0 count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    show (paidC v count || reachesW v 32 count) = paidCheck v 0 (count + 1)
    rw [ih, reachesW_eq_reachesWithin]
    -- paidCheck v 0 (count+1) = reachesWithin 32 v 0 || paidCheck v 1 count;
    -- use the iff characterization instead
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨y, h1, h2, h3⟩ := paidCheck_true_iff.mp h
        exact paidCheck_true_iff.mpr ⟨y, by omega, by omega, h3⟩
      · exact paidCheck_true_iff.mpr ⟨count, by omega, by omega, h⟩
    · intro h
      obtain ⟨y, h1, h2, h3⟩ := paidCheck_true_iff.mp h
      rw [Bool.or_eq_true]
      by_cases hy : y = count
      · exact Or.inr (hy ▸ h3)
      · exact Or.inl (paidCheck_true_iff.mpr ⟨y, by omega, by omega, h3⟩)

theorem paidReaches_eq_paidC {B v : Nat} (hv : 0 < v) :
    paidReaches B v = paidC v (B / 196609 + 1) := by
  rw [paidReaches_eq_paidCheck hv, paidC_eq_paidCheck]

/-- `test4 B = false` from three components: `forwardCheck B B`,
`bank B B` (both tiny sweeps), and one paid sweep `paidReaches B B`
(via the reflected checker). Algebra: `improved = (fcB||bkB)&&…`,
`extended = improved || (fcB && sHi)`, `pair = sB && sHi`. -/
theorem test4_false_of {B : Nat} (hB : 0 < B)
    (hfc : forwardCheck B B = false) (hbk : bank B B = false)
    (hs : paidC B (B / 196609 + 1) = false) :
    test4 B = false := by
  have hs' : paidReaches B B = false := by
    rw [paidReaches_eq_paidC hB]; exact hs
  unfold test4
  simp [hfc, hbk, hs']

end PaidCerts
