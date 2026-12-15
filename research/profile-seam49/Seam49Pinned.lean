import Seam49Unbounded
import PinnedTable
import LinkCore

/-! Link the unbounded bit-length survivors to Principia's pinned sparse predicate,
using one exact packed row. This does not build or assert the Residual11 theorem. -/

open Function
open CollatzConjecture.TriplingOneFamilySparseRequests
open CollatzConjecture.TriplingMersenneSupport
open Collatz.SeamLink (shortcutStep_eq)
open Collatz.Seam49Front (source49)
open Collatz.Seam49Unbounded (unbounded_full_fuel row_coordinates)

namespace Collatz.Seam49Pinned

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private abbrev row : RequestRay := ⟨62348415, 35831808, 44386714, 25509168⟩

private def packedRowBlock : ℕ × ℕ × String := (64, 55320603, "3d-6fzb6f9H-fxX_b57H_H-09X_b57H_H-fz3X6Htbf_B-R-qr939X20X_39S4Lb6r_7-4-rvyF5rW1X_3-ptvs9F57Nfov79RPb8d5Py3N_hH73l_If38H-53XadR-SLf1pe6_7r89-P77n8P_p1vc9_L_S1ne-2-2-yl_A4LfNf58_n-Nf4u99gfvLyXeHf5dfG6Lvjv8uXkvH87dJ89gfvLyXeHf5d3tv_G_8j97b-H47v0_8jz3T_D2tvH87dR-y74Lv7LAfP9H5LX1X9SvQ-d6hH73jf0zxfrv9lw36bfJ99WfovvwDul8l3xXe3Hff5d8l3F")

private theorem row_mem : row ∈ paperRequests := by
  unfold paperRequests
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨packedRowBlock, ?_, ?_⟩
  · exact List.mem_of_getElem? (show chunks[289]? = some packedRowBlock by decide)
  · change row ∈ decodeChunk packedRowBlock
    exact List.mem_of_getElem?
      (show (decodeChunk packedRowBlock)[53]? = some row by decide)

private theorem no_drop (base fuel x : ℕ)
    (h : ∀ i ≤ fuel, base ≤ collatzStep^[i] x) : drops base fuel x = false := by
  induction fuel generalizing x with
  | zero =>
    have hx : base ≤ x := h 0 (by omega)
    simp [drops, not_lt.mpr hx]
  | succ n ih =>
    have hx : base ≤ x := h 0 (by omega)
    have hn : ∀ i ≤ n, base ≤ collatzStep^[i] (collatzStep x) := by
      intro i hi
      rw [← Function.iterate_succ_apply]
      exact h (i+1) (by omega)
    simp [drops, not_lt.mpr hx, shortcutStep_eq, ih _ hn]

/-- There are arbitrarily large sparse parents at exact dyadic valuation 49
of their Profile214 index. The odd factor states exactness. -/
theorem pinned_sparse_unbounded (M : ℕ) :
    ∃ q ≥ M, Odd q ∧ S (10 + 144 * 2^49 * q) := by
  obtain ⟨j,hj,hfuel⟩ := unbounded_full_fuel M
  obtain ⟨q,t,hjq,ho,hp,hs⟩ := row_coordinates j
  refine ⟨q,hj.trans hjq,ho,?_⟩
  have hpar : 10 + 144*2^49*q = parent row t := hp
  have hsrc : source49 (Collatz.Seam49Unbounded.index j) = source row t := hs
  rw [hpar]
  apply sparse_of_request row_mem (by decide)
  · rw [← hpar]
    omega
  · rw [← hsrc]
    exact no_drop _ _ _ hfuel

end Collatz.Seam49Pinned

#print axioms Collatz.Seam49Pinned.pinned_sparse_unbounded
