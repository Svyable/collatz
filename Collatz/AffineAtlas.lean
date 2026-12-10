import Collatz.BasinFloor

/-! A proof-producing boundary between finite affine search and exact
universal orbit statements. The checker uses natural coefficients only.
Rejection means insufficient certificate, not absence of a meeting. -/
namespace Collatz.AffineAtlas

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

structure Ray where
  a : ℕ
  b : ℕ
  deriving DecidableEq, Repr

def Ray.eval (r : Ray) (t : ℕ) : ℕ := r.a + r.b*t

/-- Stop whenever parity would depend on the parameter. -/
def advance (r : Ray) : Option Ray :=
  if r.b % 2 = 0 then
    if r.a % 2 = 0 then some ⟨r.a/2, r.b/2⟩
    else some ⟨(3*r.a+1)/2, 3*(r.b/2)⟩
  else none

theorem advance_sound {r s : Ray} (h : advance r = some s) (t : ℕ) :
    collatzStep (r.eval t) = s.eval t := by
  rcases r with ⟨a,b⟩
  by_cases hb : b % 2 = 0
  · have hmul : b*t = 2*(b/2*t) := by
      rw [← Nat.mul_assoc, show 2*(b/2) = b by omega]
    by_cases ha : a % 2 = 0
    · simp [advance, hb, ha] at h
      subst s
      change collatzStep (a+b*t) = a/2 + b/2*t
      unfold collatzStep
      split_ifs <;> omega
    · simp [advance, hb, ha] at h
      subst s
      change collatzStep (a+b*t) = (3*a+1)/2 + 3*(b/2)*t
      rw [Nat.mul_assoc]
      unfold collatzStep
      split_ifs <;> omega
  · simp [advance, hb] at h

def trace : ℕ → Ray → Option Ray
  | 0, r => some r
  | n+1, r =>
    match advance r with
    | none => none
    | some s => trace n s

theorem trace_sound (n : ℕ) {r s : Ray} (h : trace n r = some s) (t : ℕ) :
    collatzStep^[n] (r.eval t) = s.eval t := by
  induction n generalizing r with
  | zero =>
    simp [trace] at h
    subst s
    rfl
  | succ n ih =>
    cases hstep : advance r with
    | none => simp [trace, hstep] at h
    | some q =>
      simp only [trace, hstep] at h
      rw [Function.iterate_succ_apply, advance_sound hstep t]
      exact ih h

structure Certificate where
  root : Ray
  smaller : Ray
  meeting : Ray
  leftClock : ℕ
  rightClock : ℕ
  deriving DecidableEq, Repr

def Valid (c : Certificate) : Prop :=
  c.smaller.a < c.root.a ∧ c.smaller.b ≤ c.root.b ∧
  trace c.leftClock c.root = some c.meeting ∧
  trace c.rightClock c.smaller = some c.meeting

instance (c : Certificate) : Decidable (Valid c) := by
  unfold Valid
  infer_instance

/-- Exact soundness, including unequal clocks. No finite sampling. -/
theorem valid_escape {c : Certificate} (h : Valid c) :
    BasinFloor.EscapeRay c.root.a c.root.b := by
  intro t
  obtain ⟨ha,hb,hl,hr⟩ := h
  have hs : c.smaller.b*t ≤ c.root.b*t := Nat.mul_le_mul_right t hb
  refine ⟨c.smaller.eval t, ?_, c.leftClock, c.rightClock, ?_⟩
  · unfold Ray.eval
    omega
  · exact (trace_sound _ hl t).trans (trace_sound _ hr t).symm

/-- A fixed modulus makes the finite atlas easy to enumerate and audit. -/
structure Row where
  residue : ℕ
  smaller : Ray
  meeting : Ray
  leftClock : ℕ
  rightClock : ℕ

def Row.certificate (r : Row) : Certificate :=
  ⟨⟨r.residue, 1536⟩, r.smaller, r.meeting, r.leftClock, r.rightClock⟩

def atlas : List Row := [
  ⟨39, ⟨38, 1458⟩, ⟨38, 1458⟩, 8, 0⟩,
  ⟨63, ⟨47, 1152⟩, ⟨182, 4374⟩, 8, 6⟩,
  ⟨123, ⟨118, 1458⟩, ⟨118, 1458⟩, 8, 0⟩,
  ⟨175, ⟨167, 1458⟩, ⟨167, 1458⟩, 8, 0⟩,
  ⟨199, ⟨190, 1458⟩, ⟨190, 1458⟩, 8, 0⟩,
  ⟨219, ⟨209, 1458⟩, ⟨209, 1458⟩, 8, 0⟩,
  ⟨295, ⟨281, 1458⟩, ⟨281, 1458⟩, 8, 0⟩,
  ⟨319, ⟨239, 1152⟩, ⟨911, 4374⟩, 8, 6⟩,
  ⟨367, ⟨349, 1458⟩, ⟨524, 2187⟩, 9, 1⟩,
  ⟨379, ⟨361, 1458⟩, ⟨361, 1458⟩, 8, 0⟩,
  ⟨411, ⟨391, 1458⟩, ⟨587, 2187⟩, 9, 1⟩,
  ⟨475, ⟨452, 1458⟩, ⟨452, 1458⟩, 8, 0⟩,
  ⟨487, ⟨463, 1458⟩, ⟨695, 2187⟩, 9, 1⟩,
  ⟨687, ⟨653, 1458⟩, ⟨653, 1458⟩, 8, 0⟩,
  ⟨711, ⟨676, 1458⟩, ⟨676, 1458⟩, 8, 0⟩,
  ⟨799, ⟨759, 1458⟩, ⟨1139, 2187⟩, 9, 1⟩,
  ⟨807, ⟨767, 1458⟩, ⟨767, 1458⟩, 8, 0⟩,
  ⟨831, ⟨623, 1152⟩, ⟨2369, 4374⟩, 8, 6⟩,
  ⟨879, ⟨835, 1458⟩, ⟨1253, 2187⟩, 9, 1⟩,
  ⟨891, ⟨847, 1458⟩, ⟨847, 1458⟩, 8, 0⟩,
  ⟨895, ⟨671, 1152⟩, ⟨3827, 6561⟩, 9, 7⟩,
  ⟨943, ⟨896, 1458⟩, ⟨896, 1458⟩, 8, 0⟩,
  ⟨967, ⟨919, 1458⟩, ⟨919, 1458⟩, 8, 0⟩,
  ⟨987, ⟨938, 1458⟩, ⟨938, 1458⟩, 8, 0⟩,
  ⟨999, ⟨949, 1458⟩, ⟨1424, 2187⟩, 9, 1⟩,
  ⟨1063, ⟨1010, 1458⟩, ⟨1010, 1458⟩, 8, 0⟩,
  ⟨1087, ⟨815, 1152⟩, ⟨3098, 4374⟩, 8, 6⟩,
  ⟨1147, ⟨1090, 1458⟩, ⟨1090, 1458⟩, 8, 0⟩,
  ⟨1243, ⟨1181, 1458⟩, ⟨1181, 1458⟩, 8, 0⟩,
  ⟨1311, ⟨1245, 1458⟩, ⟨1868, 2187⟩, 9, 1⟩,
  ⟨1407, ⟨1055, 1152⟩, ⟨6014, 6561⟩, 9, 7⟩,
  ⟨1435, ⟨1363, 1458⟩, ⟨2045, 2187⟩, 9, 1⟩,
  ⟨1455, ⟨1382, 1458⟩, ⟨1382, 1458⟩, 8, 0⟩,
  ⟨1479, ⟨1405, 1458⟩, ⟨1405, 1458⟩, 8, 0⟩
]

/-- Each Boolean test is reduced by the kernel, not a trusted external oracle. -/
theorem atlas_checks : atlas.all (fun r => decide (Valid r.certificate)) = true := by
  decide

theorem atlas_row_valid {r : Row} (h : r ∈ atlas) : Valid r.certificate := by
  exact of_decide_eq_true ((List.all_eq_true.mp atlas_checks) r h)

def Covered (n : ℕ) : Prop := n % 1536 ∈ atlas.map Row.residue

theorem covered_escape {n : ℕ} (h : Covered n) :
    ∃ m : ℕ, m < n ∧ BasinFloor.Meet collatzStep n m := by
  obtain ⟨r, hr, he⟩ := List.mem_map.mp h
  have ray := valid_escape (atlas_row_valid hr)
  change BasinFloor.EscapeRay r.residue 1536 at ray
  obtain ⟨m, hm, hmeet⟩ := ray (n/1536)
  have hn : n = r.residue + 1536*(n/1536) := by
    rw [he]
    exact (Nat.mod_add_div n 1536).symm
  exact ⟨m, by rwa [← hn] at hm, by rwa [← hn] at hmeet⟩

theorem primitive_not_covered {n : ℕ} (h : BasinFloor.Primitive n) :
    ¬ Covered n := by
  intro hc
  obtain ⟨m, hm, he⟩ := covered_escape hc
  have hl := BasinFloor.floor_le_of_meet he
  rw [h.2] at hl
  omega

def AtlasFrontier : Prop :=
  ∀ n : ℕ, 1 < n → BasinFloor.FrontierMask n → ¬ Covered n →
    ∃ m : ℕ, m < n ∧ BasinFloor.Meet collatzStep n m

/-- The reduced statement implies the full original conjecture, and conversely. -/
theorem collatz_iff_atlas_frontier : collatzConjecture ↔ AtlasFrontier := by
  rw [BasinFloor.collatz_iff_masked_frontier]
  constructor
  · intro h n hn hm _
    exact h n hn hm
  · intro h n hn hm
    classical
    by_cases hc : Covered n
    · exact covered_escape hc
    · exact h n hn hm hc

end Collatz.AffineAtlas

#print axioms Collatz.AffineAtlas.advance_sound
#print axioms Collatz.AffineAtlas.trace_sound
#print axioms Collatz.AffineAtlas.valid_escape
#print axioms Collatz.AffineAtlas.atlas_checks
#print axioms Collatz.AffineAtlas.atlas_row_valid
#print axioms Collatz.AffineAtlas.covered_escape
#print axioms Collatz.AffineAtlas.primitive_not_covered
#print axioms Collatz.AffineAtlas.collatz_iff_atlas_frontier
