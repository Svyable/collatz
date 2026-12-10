import Collatz.Engine
import Collatz.InverseGatePhase

/-! Engine adapter. The rank is supplied explicitly; no inference of sparse
membership or of upstream Residual11 membership is made. -/
namespace Collatz.InverseGateEngine

theorem step_eq_engine : InverseGatePhase.step = collatzStep := rfl

theorem walk_eq_engine (d n : ℕ) :
    InverseGatePhase.walk d n = collatzStep^[d] n := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    rw [InverseGatePhase.walk, Function.iterate_succ_apply, step_eq_engine]
    exact ih _

/-- Exact one-gate reduction under the original rank wallet. -/
theorem profile_of_inverse_phase
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    (admitted : ℕ → Prop) (rank : ℕ → ℕ) (B a d k r s : ℕ)
    (below : ∀ c, 0 < c → admitted c → rank c < rank B →
      (P c ↔ P (9*c-1)))
    (ha : admitted (10+144*k)) (hr : rank (10+144*k) < rank B)
    (phase : 2^d*(collatzStep^[a] B) = 2+27*k)
    (meeting : collatzStep^[r] (81*(2^d*(collatzStep^[a] B))-10) =
      collatzStep^[s] (9*B-1)) :
    P B ↔ P (9*B-1) := by
  apply InverseGatePhase.one_gate_bridge hp B a d k r s
  · simpa only [walk_eq_engine] using phase
  · simpa only [walk_eq_engine] using meeting
  · exact below _ (by omega) ha hr

#print axioms step_eq_engine
#print axioms walk_eq_engine
#print axioms profile_of_inverse_phase

end Collatz.InverseGateEngine
