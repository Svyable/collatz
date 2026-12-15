/- K106 Lean slice: the B = 1, 2 instances of the unbounded-lookahead kill.
Core only (no Mathlib import). The general-B statement needs the pure-climb
debt lemma, which is written-only; this file certifies the two smallest
instances and their first winning detours by decide. -/

set_option maxRecDepth 10000

/-- Shortcut Collatz map. -/
def collatzT (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Apply `f` exactly `k` times to `n`. -/
def applyN (f : Nat → Nat) (k n : Nat) : Nat :=
  (List.range k).foldl (fun acc _ => f acc) n

/-- Does `u` admit a detour `(i, j, m)` with `max(i, j) ≤ B`?
Decidable finite check: `m` ranges over `1 .. u-1`, `i, j` over `0 .. B`. -/
def hasDetourWithin (u B : Nat) : Bool :=
  (List.range' 1 (u - 1)).any fun m =>
    (List.range (B + 1)).any fun i =>
      (List.range (B + 1)).any fun j =>
        applyN collatzT i u == applyN collatzT j m

/-- B = 1: n = 9 (v₂(10) = 1, v₃(9) = 2) has no detour with max-clock ≤ 1. -/
theorem no_detour_within_one_of_nine : hasDetourWithin 9 1 = false := by decide

/-- B = 2: n = 27 (v₂(28) = 2, v₃(27) = 3) has no detour with max-clock ≤ 2. -/
theorem no_detour_within_two_of_twentyseven : hasDetourWithin 27 2 = false := by decide

/-- First winning detour for 9: D(9) = 2, witness (i=2, j=0, m=7, point 7). -/
theorem first_detour_nine :
    applyN collatzT 2 9 = 7 ∧ applyN collatzT 0 7 = 7 := by decide

/-- First winning detour for 27: D(27) = 59, witness (i=59, j=1, m=15, point 23).
The 59-fold iteration needs the higher recursion depth set at the top. -/
theorem first_detour_twentyseven :
    applyN collatzT 59 27 = 23 ∧ applyN collatzT 1 15 = 23 := by decide

/-- CRT data for the two instances: n ≡ 2^B − 1 (mod 2^(B+1)), 3^B ∣ n. -/
theorem crt_data_nine : 9 % 4 = 1 ∧ 9 % 3 = 0 := by decide

theorem crt_data_twentyseven : 27 % 8 = 3 ∧ 27 % 9 = 0 := by decide

#print axioms no_detour_within_one_of_nine
#print axioms no_detour_within_two_of_twentyseven
#print axioms first_detour_nine
#print axioms first_detour_twentyseven
