import ProfileDyadicSeam
import PinnedSparse

open Function
open CollatzConjecture.TriplingOneFamilySparseRequests
open Collatz.ProfileDyadicSeam (gain affine_source_drop)

namespace Collatz.SeamLink

def modulus : ℕ := 144 * 2^50

def period (r : RequestRay) : ℕ := modulus / modulus.gcd r.parentStride

def incompatible (r : RequestRay) : Bool :=
  decide (¬ r.parentBase ≡ 10 [MOD modulus.gcd r.parentStride])

structure Leaf where
  t0 : ℕ
  clock : ℕ
  scale : ℕ

def accept (r : RequestRay) (l : Leaf) : Bool :=
  let y := source r l.t0
  decide (parent r l.t0 ≡ 10 [MOD modulus]) &&
  decide (l.t0 < period r) &&
  decide (r.sourceStride * period r = 2^l.clock * l.scale) &&
  decide (l.clock ≤ Nat.size y ∧ 0 < collatzStep^[l.clock] y ∧
    collatzStep^[l.clock] y < y ∧ gain l.clock y * l.scale ≤ 2^l.clock * l.scale)

theorem shortcutStep_eq : CollatzConjecture.shortcutStep = collatzStep := by
  funext n
  simp only [CollatzConjecture.shortcutStep, Nat.even_iff, collatzStep]

private theorem iterate_drop {n x j : ℕ} (h : 0 < collatzStep^[j] x ∧ collatzStep^[j] x < n) :
    drops n j x = true := by
  induction j generalizing x with
  | zero => simpa [drops] using h
  | succ j ih =>
      simp only [drops, Bool.or_eq_true, shortcutStep_eq]
      exact Or.inr (ih (by simpa only [Function.iterate_succ_apply] using h))

theorem accept_sound {r : RequestRay} {l : Leaf} (ok : accept r l = true)
    {t : ℕ} (ht : parent r t ≡ 10 [MOD modulus]) :
    drops (source r t) (Nat.size (source r t)) (source r t) = true := by
  unfold accept at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hc, hb⟩, hs⟩, hsize, hp, hd, hg⟩ := ok
  have hm : t ≡ l.t0 [MOD period r] :=
    (Nat.ModEq.add_left_cancel' r.parentBase (ht.trans hc.symm)).cancel_left_div_gcd
      (by decide : 0 < modulus)
  have ht0 : t % period r = l.t0 := by
    change t % period r = l.t0 % period r at hm
    rwa [Nat.mod_eq_of_lt hb] at hm
  have hu : t = l.t0 + period r * (t / period r) := by
    simpa only [ht0] using (Nat.mod_add_div t (period r)).symm
  have hx : source r t = source r l.t0 + 2^l.clock * (l.scale * (t / period r)) := by
    conv_lhs => rw [hu]
    unfold source
    rw [Nat.mul_add, ← Nat.mul_assoc, hs, Nat.mul_assoc, Nat.add_assoc]
  apply drops_mono _ _ l.clock _
  · apply hsize.trans
    exact Nat.size_le_size (by rw [hx]; omega)
  · exact iterate_drop (by rw [hx]; exact affine_source_drop hp hd hg _)

theorem incompatible_sound {r : RequestRay} (ok : incompatible r = true) {t : ℕ}
    (ht : parent r t ≡ 10 [MOD modulus]) : False := by
  have no := of_decide_eq_true ok
  apply no
  have hg : modulus.gcd r.parentStride ∣ r.parentStride := Nat.gcd_dvd_right _ _
  have hb : parent r t ≡ r.parentBase [MOD modulus.gcd r.parentStride] := by
    unfold parent
    have hz : r.parentStride * t ≡ 0 [MOD modulus.gcd r.parentStride] := by
      simp [Nat.ModEq, Nat.mod_eq_zero_of_dvd (hg.trans (dvd_mul_right _ _))]
    simpa only [Nat.add_zero] using hz.add_left r.parentBase
  exact hb.symm.trans (ht.of_dvd (Nat.gcd_dvd_left _ _))

def checkBlock : List RequestRay → List Leaf → Bool
  | [], ls => ls.isEmpty
  | r :: rs, ls =>
    if incompatible r then checkBlock rs ls else
      match ls with
      | [] => false
      | l :: tail => accept r l && checkBlock rs tail

theorem checkBlock_sound {rs : List RequestRay} {ls : List Leaf} (ok : checkBlock rs ls = true)
    {r : RequestRay} (hr : r ∈ rs) {t : ℕ} (ht : parent r t ≡ 10 [MOD modulus]) :
    drops (source r t) (Nat.size (source r t)) (source r t) = true := by
  induction rs generalizing ls with
  | nil => simp at hr
  | cons a as ih =>
      simp only [checkBlock] at ok
      split at ok
      · rename_i h
        rcases List.mem_cons.mp hr with he | hl
        · subst a
          exact False.elim (incompatible_sound h ht)
        · exact ih ok hl
      · cases ls with
        | nil => contradiction
        | cons l tail =>
          simp only [Bool.and_eq_true] at ok
          rcases List.mem_cons.mp hr with he | hl
          · subst a
            exact accept_sound ok.1 ht
          · exact ih ok.2 hl

end Collatz.SeamLink

#print axioms Collatz.SeamLink.checkBlock_sound
