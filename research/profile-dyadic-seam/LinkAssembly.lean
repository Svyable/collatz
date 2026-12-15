import PinnedTable
import LinkCore

open CollatzConjecture.TriplingMersenneSupport
open CollatzConjecture.TriplingOneFamilySparseRequests

namespace Collatz.SeamLink

inductive Verified : List (ℕ × ℕ × String) → Prop
  | nil : Verified []
  | cons {p ps} (ls : List Leaf) (ok : checkBlock (decodeChunk p) ls = true)
      (tail : Verified ps) : Verified (p :: ps)

theorem Verified.sound {ps : List (ℕ × ℕ × String)} (v : Verified ps)
    {r : RequestRay} (hr : r ∈ ps.flatMap decodeChunk) {t : ℕ}
    (ht : parent r t ≡ 10 [MOD modulus]) :
    drops (source r t) (Nat.size (source r t)) (source r t) = true := by
  induction v with
  | nil => simp at hr
  | cons _ ok _ ih =>
      simp only [List.flatMap_cons, List.mem_append] at hr
      exact hr.elim (fun h => checkBlock_sound ok h ht) ih

theorem exclusion_of_checks {ls : List Leaf}
    (base : checkBlock initialRequests ls = true) (rest : Verified chunks) (q : ℕ) :
    ¬ S (10 + modulus * q) := by
  intro h
  obtain ⟨r, hr, t, _, hparent, _, hsurvives⟩ := sparse_iff.mp h
  have ht : parent r t ≡ 10 [MOD modulus] := by
    rw [hparent]
    simp [Nat.ModEq, Nat.add_mod]
  change r ∈ initialRequests ++ chunks.flatMap decodeChunk at hr
  have hdrop := (List.mem_append.mp hr).elim
    (fun hmem => checkBlock_sound base hmem ht) (fun hmem => rest.sound hmem ht)
  rw [hdrop] at hsurvives
  exact Bool.noConfusion hsurvives

end Collatz.SeamLink

#print axioms Collatz.SeamLink.exclusion_of_checks
