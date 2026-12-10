import Collatz.PaidConnectivity
import Collatz.PrincipiaShadow

/-! A clock filtration on paid connectivity. Count orbit edges, not gate edges.
A first paid gate can be extracted before any rank premise has been used.
Combine this with the signed-shadow obstruction without assuming that
bounded nonmeeting implies global nonmeeting. -/
namespace Collatz.ClockGateBridge

open Collatz.PaidConnectivity

/-- Total two-arm clock, rather than the maximum of the two clocks. -/
def BoundedMeet (step : ℕ → ℕ) (K x y : ℕ) : Prop :=
  ∃ a b : ℕ, a + b ≤ K ∧ step^[a] x = step^[b] y

theorem meet_mono {step : ℕ → ℕ} {K L x y : ℕ}
    (h : BoundedMeet step K x y) (hKL : K ≤ L) :
    BoundedMeet step L x y := by
  obtain ⟨a, b, hab, he⟩ := h
  exact ⟨a, b, le_trans hab hKL, he⟩

/-- Concatenate meetings by synchronizing the middle orbit. -/
theorem meet_add {step : ℕ → ℕ} {K L x y z : ℕ}
    (h : BoundedMeet step K x y) (g : BoundedMeet step L y z) :
    BoundedMeet step (K + L) x z := by
  obtain ⟨a, b, hab, he⟩ := h
  obtain ⟨c, d, hcd, ge⟩ := g
  refine ⟨c + a, b + d, by omega, ?_⟩
  calc
    step^[c + a] x = step^[c] (step^[a] x) := by
      rw [Function.iterate_add_apply]
    _ = step^[c] (step^[b] y) := congrArg (step^[c]) he
    _ = step^[c + b] y := by rw [Function.iterate_add_apply]
    _ = step^[b + c] y := by rw [Nat.add_comm c b]
    _ = step^[b] (step^[c] y) := by rw [Function.iterate_add_apply]
    _ = step^[b] (step^[d] z) := congrArg (step^[b]) ge
    _ = step^[b + d] z := by rw [Function.iterate_add_apply]

theorem meet_refl (step : ℕ → ℕ) (x : ℕ) : BoundedMeet step 0 x x :=
  ⟨0, 0, by omega, rfl⟩

/-- Orbit edges cost one, paid gates cost zero. The path is finite even
when its clock budget is zero. Both directions are explicit. -/
inductive ClockPath (step : ℕ → ℕ) (paid : ℕ → ℕ → Prop) :
    ℕ → ℕ → ℕ → Prop where
  | refl (x : ℕ) : ClockPath step paid 0 x x
  | forward (x : ℕ) : ClockPath step paid 1 x (step x)
  | backward (x : ℕ) : ClockPath step paid 1 (step x) x
  | gateForward {x y : ℕ} (h : paid x y) : ClockPath step paid 0 x y
  | gateBackward {x y : ℕ} (h : paid x y) : ClockPath step paid 0 y x
  | concat {K L x y z : ℕ} (h : ClockPath step paid K x y)
      (g : ClockPath step paid L y z) : ClockPath step paid (K + L) x z

theorem reverse_path {step : ℕ → ℕ} {paid : ℕ → ℕ → Prop} {K x y : ℕ}
    (h : ClockPath step paid K x y) : ClockPath step paid K y x := by
  induction h with
  | refl x => exact ClockPath.refl x
  | forward x => exact ClockPath.backward x
  | backward x => exact ClockPath.forward x
  | gateForward h => exact ClockPath.gateBackward h
  | gateBackward h => exact ClockPath.gateForward h
  | concat _ _ ih₁ ih₂ =>
    simpa only [Nat.add_comm] using ClockPath.concat ih₂ ih₁

theorem forget_clock {step : ℕ → ℕ} {paid : ℕ → ℕ → Prop} {K x y : ℕ}
    (h : ClockPath step paid K x y) : Reach step paid x y := by
  induction h with
  | refl x => exact Reach.refl x
  | forward x => exact Reach.orbit x
  | backward x => exact Reach.symm (Reach.orbit x)
  | gateForward h => exact Reach.gate h
  | gateBackward h => exact Reach.symm (Reach.gate h)
  | concat _ _ ih₁ ih₂ => exact Reach.trans ih₁ ih₂

theorem assign_clock {step : ℕ → ℕ} {paid : ℕ → ℕ → Prop} {x y : ℕ}
    (h : Reach step paid x y) : ∃ K, ClockPath step paid K x y := by
  induction h with
  | refl x => exact ⟨0, ClockPath.refl x⟩
  | orbit x => exact ⟨1, ClockPath.forward x⟩
  | gate h => exact ⟨0, ClockPath.gateForward h⟩
  | symm _ ih =>
    obtain ⟨K, hK⟩ := ih
    exact ⟨K, reverse_path hK⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨K, hK⟩ := ih₁
    obtain ⟨L, hL⟩ := ih₂
    exact ⟨K + L, ClockPath.concat hK hL⟩

theorem reach_iff_clock (step : ℕ → ℕ) (paid : ℕ → ℕ → Prop) (x y : ℕ) :
    Reach step paid x y ↔ ∃ K, ClockPath step paid K x y :=
  ⟨assign_clock, fun ⟨_, h⟩ => forget_clock h⟩

/-- A gate endpoint reached before consuming any paid premise. -/
def FirstGate (step : ℕ → ℕ) (paid : ℕ → ℕ → Prop) (K x : ℕ) : Prop :=
  ∃ a b : ℕ, paid a b ∧
    (BoundedMeet step K x a ∨ BoundedMeet step K x b)

theorem first_gate_mono {step : ℕ → ℕ} {paid : ℕ → ℕ → Prop} {K L x : ℕ}
    (h : FirstGate step paid K x) (hKL : K ≤ L) : FirstGate step paid L x := by
  obtain ⟨a, b, hp, hm | hm⟩ := h
  · exact ⟨a, b, hp, Or.inl (meet_mono hm hKL)⟩
  · exact ⟨a, b, hp, Or.inr (meet_mono hm hKL)⟩

theorem first_gate_prepend {step : ℕ → ℕ} {paid : ℕ → ℕ → Prop}
    {K L x y : ℕ} (h : BoundedMeet step K x y)
    (g : FirstGate step paid L y) : FirstGate step paid (K + L) x := by
  obtain ⟨a, b, hp, hm | hm⟩ := g
  · exact ⟨a, b, hp, Or.inl (meet_add h hm)⟩
  · exact ⟨a, b, hp, Or.inr (meet_add h hm)⟩

/-- First-gate extraction: either a proof is orbit-only up to the
budget, or the starting orbit can meet an endpoint of a paid gate
within the same total budget. No assumptions on the gates are needed. -/
theorem first_gate_or_meet {step : ℕ → ℕ} {paid : ℕ → ℕ → Prop} {K x y : ℕ}
    (h : ClockPath step paid K x y) :
    BoundedMeet step K x y ∨ FirstGate step paid K x := by
  induction h with
  | refl x => exact Or.inl (meet_refl step x)
  | forward x =>
    exact Or.inl ⟨1, 0, by omega, by simp⟩
  | backward x =>
    exact Or.inl ⟨0, 1, by omega, by simp⟩
  | gateForward h =>
    exact Or.inr ⟨_, _, h, Or.inl (meet_refl step _)⟩
  | gateBackward h =>
    exact Or.inr ⟨_, _, h, Or.inr (meet_refl step _)⟩
  | concat _ _ ih₁ ih₂ =>
    rcases ih₁ with hm | hg
    · rcases ih₂ with hn | hf
      · exact Or.inl (meet_add hm hn)
      · exact Or.inr (first_gate_prepend hm hf)
    · exact Or.inr (first_gate_mono hg (by omega))

theorem rank_first_gate {admitted : ℕ → Prop} {rank : ℕ → ℕ} {K B : ℕ}
    (h : ClockPath collatzStep (Paid admitted rank B) K B (9 * B - 1)) :
    BoundedMeet collatzStep K B (9 * B - 1) ∨
      ∃ c : ℕ, 0 < c ∧ admitted c ∧ rank c < rank B ∧
        (BoundedMeet collatzStep K B c ∨
          BoundedMeet collatzStep K B (9 * c - 1)) := by
  rcases first_gate_or_meet h with hm | hg
  · exact Or.inl hm
  · obtain ⟨a, b, hp, hm⟩ := hg
    rcases hp with ⟨pos, ha, hr, rfl⟩
    exact Or.inr ⟨a, pos, ha, hr, hm⟩

/-- Quantifier order: for every finite budget, one adjacent-family
parent forces a first paid gate for EVERY admission predicate and rank.
This is a necessary condition for a clocked proof, not existence of
such a proof or membership in the upstream sparse residual. -/
theorem adjacent_shadow_forces_gate (K : ℕ) :
    ∃ j : ℕ, ∀ (admitted : ℕ → Prop) (rank : ℕ → ℕ),
      let B := 3178 + 4608 * j
      ClockPath collatzStep (Paid admitted rank B) K B (9 * B - 1) →
      ∃ c : ℕ, 0 < c ∧ admitted c ∧ rank c < rank B ∧
        (BoundedMeet collatzStep K B c ∨
          BoundedMeet collatzStep K B (9 * c - 1)) := by
  obtain ⟨j, hj⟩ := Collatz.PrincipiaShadow.adjacent_subfamily_no_uniform_meeting K
  refine ⟨j, ?_⟩
  intro admitted rank
  dsimp only
  intro h
  rcases rank_first_gate h with hm | hg
  · obtain ⟨a, b, hab, he⟩ := hm
    have he' : collatzStep^[a] (3178 + 4608 * j) =
        collatzStep^[b] (28601 + 41472 * j) := by
      rw [show 28601 + 41472 * j = 9 * (3178 + 4608 * j) - 1 by omega]
      exact he
    exact (hj a (by omega) b (by omega) he').elim
  · exact hg

#print axioms meet_add
#print axioms reach_iff_clock
#print axioms first_gate_or_meet
#print axioms rank_first_gate
#print axioms adjacent_shadow_forces_gate

end Collatz.ClockGateBridge
