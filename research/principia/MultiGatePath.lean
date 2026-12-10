import Collatz.Community.Ledger.OneFamilyStepBridge

/-! Arbitrary finite paid-gate paths, with all payments relative to the
original wallet. Pinned upstream 11eed2df36508618af4ec2a3df933af752e8d6d2.
No claim of certification before the dedicated audit. -/
namespace CollatzConjecture.MultiGatePath

def Meet (clock x y : ℕ) : Prop :=
  ∃ a b : ℕ, a ≤ clock ∧ b ≤ clock ∧ shortcutStep^[a] x = shortcutStep^[b] y

private theorem labels {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (a x : ℕ) :
    P x ↔ P (shortcutStep^[a] x) := by
  induction a generalizing x with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply]
    exact (hp x).trans (ih _)

theorem meet_sound {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {clock x y : ℕ}
    (h : Meet clock x y) : P x ↔ P y := by
  obtain ⟨a,b,_,_,eq⟩ := h
  have l := labels hp a x
  rw [eq] at l
  exact l.trans (labels hp b y).symm

inductive Edge (clock B : ℕ) : ℕ → ℕ → Prop where
  | ordinary {x y : ℕ} : Meet clock x y → Edge clock B x y
  | up (c : ℕ) : TriplingMersenneSupport.S c → c < B →
      Edge clock B c (9*c-1)
  | down (c : ℕ) : TriplingMersenneSupport.S c → c < B →
      Edge clock B (9*c-1) c

inductive Path (clock B : ℕ) : ℕ → ℕ → Prop where
  | nil (x : ℕ) : Path clock B x x
  | cons {x y z : ℕ} : Edge clock B x y → Path clock B y z → Path clock B x z

theorem edge_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {clock B x y : ℕ} (hB : TriplingMersenneSupport.S B)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B)
    (e : Edge clock B x y) : P x ↔ P y := by
  cases e with
  | ordinary h => exact meet_sound hp h
  | up c hs lt => exact OneFamilyStepBridge.q_of_sparse_below hB hs lt below
  | down c hs lt => exact (OneFamilyStepBridge.q_of_sparse_below hB hs lt below).symm

theorem path_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {clock B x y : ℕ} (hB : TriplingMersenneSupport.S B)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B)
    (p : Path clock B x y) : P x ↔ P y := by
  induction p with
  | nil x => exact Iff.rfl
  | cons e rest ih => exact (edge_sound hp hB below e).trans ih

def Covered (clock B : ℕ) : Prop := Path clock B B (9*B-1)

theorem covered_step (clock : ℕ) : OneFamilyResidual.StepOn (Covered clock) := by
  intro P hp B pB hS hC below
  exact path_sound hp hS below hC

/-- Composable with any already certified residual, without importing
another proposed extension or granting a new axiom. -/
theorem shrink {R : ℕ → Prop} (off : OneFamilyResidual.StepOn (fun B => ¬ R B))
    (clock : ℕ) : OneFamilyResidual.StepOn (fun B => ¬ (R B ∧ ¬ Covered clock B)) := by
  intro P hp B pB hS h below
  by_cases hr : R B
  · have hc : Covered clock B := by
      by_contra hn
      exact h ⟨hr,hn⟩
    exact covered_step clock P hp B pB hS hc below
  · exact off P hp B pB hS hr below

theorem collatz_iff_stepOn_multigate {R : ℕ → Prop}
    (off : OneFamilyResidual.StepOn (fun B => ¬ R B)) (clock : ℕ) :
    (∀ n, 0 < n → ReachesOne n) ↔
      OneFamilyResidual.StepOn (fun B => R B ∧ ¬ Covered clock B) :=
  OneFamilyResidual.collatz_iff_stepOn_residual (shrink off clock)

open TriplingOneFamilySparseRequests

private theorem first_sparse (t : ℕ)
    (h : drops (615+576*t) (Nat.size (615+576*t)) (615+576*t) = false) :
    TriplingMersenneSupport.S (154+144*t) := by
  let r : RequestRay := ⟨615,576,154,144⟩
  have mem : r ∈ TriplingMersenneSupport.paperRequests :=
    List.mem_of_getElem? (show TriplingMersenneSupport.paperRequests[0]? = some r from rfl)
  change sparse Nat.size TriplingMersenneSupport.paperRequests (parent r t) = true
  exact sparse_of_request mem (by decide) (by change (154+144*t)%144=10; omega) h

theorem root_sparse : TriplingMersenneSupport.S 947530 := by
  let r : RequestRay := ⟨12799,6912,136522,73728⟩
  have mem : r ∈ TriplingMersenneSupport.paperRequests :=
    List.mem_of_getElem? (show TriplingMersenneSupport.paperRequests[1]? = some r from rfl)
  change sparse Nat.size TriplingMersenneSupport.paperRequests (parent r 11) = true
  exact sparse_of_request mem (by decide) (by decide) (by decide +kernel)

private theorem gate494 : TriplingMersenneSupport.S 71146 := by
  exact first_sparse 493 (by decide +kernel)
private theorem gate5 : TriplingMersenneSupport.S 730 := by
  exact first_sparse 4 (by decide +kernel)
private theorem gate51 : TriplingMersenneSupport.S 7354 := by
  exact first_sparse 50 (by decide +kernel)

/-- Concrete path with three paid gates. Every ordinary edge is checked by
kernel reduction at clocks at most 24. -/
theorem witness_path : Covered 24 947530 := by
  unfold Covered
  change Path 24 947530 8527769
  apply Path.cons (y := 640313)
  · exact Edge.ordinary ⟨18,0,by decide,by decide,by decide +kernel⟩
  apply Path.cons (y := 71146)
  · exact Edge.down 71146 gate494 (by decide)
  apply Path.cons (y := 53290)
  · exact Edge.ordinary ⟨21,19,by decide,by decide,by decide +kernel⟩
  apply Path.cons (y := 6569)
  · exact Edge.ordinary ⟨8,24,by decide,by decide,by decide +kernel⟩
  apply Path.cons (y := 730)
  · exact Edge.down 730 gate5 (by decide)
  apply Path.cons (y := 442)
  · exact Edge.ordinary ⟨4,16,by decide,by decide,by decide +kernel⟩
  apply Path.cons (y := 7354)
  · exact Edge.ordinary ⟨4,16,by decide,by decide,by decide +kernel⟩
  apply Path.cons (y := 66185)
  · exact Edge.up 7354 gate51 (by decide)
  apply Path.cons (y := 29818)
  · exact Edge.ordinary ⟨17,0,by decide,by decide,by decide +kernel⟩
  apply Path.cons (y := 15130)
  · exact Edge.ordinary ⟨24,4,by decide,by decide,by decide +kernel⟩
  apply Path.cons (y := 11962)
  · exact Edge.ordinary ⟨11,17,by decide,by decide,by decide +kernel⟩
  apply Path.cons (y := 10522)
  · exact Edge.ordinary ⟨21,24,by decide,by decide,by decide +kernel⟩
  apply Path.cons (y := 236890)
  · exact Edge.ordinary ⟨10,24,by decide,by decide,by decide +kernel⟩
  apply Path.cons (y := 315802)
  · exact Edge.ordinary ⟨17,19,by decide,by decide,by decide +kernel⟩
  apply Path.cons (y := 665434)
  · exact Edge.ordinary ⟨15,24,by decide,by decide,by decide +kernel⟩
  apply Path.cons (y := 8527769)
  · exact Edge.ordinary ⟨22,13,by decide,by decide,by decide +kernel⟩
  exact Path.nil _

/-- Infinite symbolic family extending the earlier numerical cross-gate
witness in PR #5. This alone does not establish simultaneous sparseness. -/
private theorem st {x y : ℕ}
    (h : (x % 2 = 0 ∧ 2*y=x) ∨ (x % 2 = 1 ∧ 2*y=3*x+1)) :
    shortcutStep x = y := by
  rcases h with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · have e : Even x := Nat.even_iff.mpr h0
    simp only [shortcutStep,e,ite_true]; omega
  · have e : ¬ Even x := by rw [Nat.even_iff]; omega
    simp only [shortcutStep,e,ite_false]; omega

private theorem it {n x y z : ℕ} (h : shortcutStep x = y)
    (h' : shortcutStep^[n] y = z) : shortcutStep^[n+1] x = z := by
  rw [Function.iterate_succ_apply,h,h']

theorem sym_loB (t : ℕ) :
    shortcutStep^[6] (7498+294912*t) = 1055+41472*t :=
  (it (st (y := 3749+147456*t) (by omega))
    (it (st (y := 5624+221184*t) (by omega))
    (it (st (y := 2812+110592*t) (by omega))
    (it (st (y := 1406+55296*t) (by omega))
    (it (st (y := 703+27648*t) (by omega))
    (it (st (y := 1055+41472*t) (by omega))
    (rfl)))))))

theorem sym_loC (t : ℕ) :
    shortcutStep^[4] (5626+221184*t) = 1055+41472*t :=
  (it (st (y := 2813+110592*t) (by omega))
    (it (st (y := 4220+165888*t) (by omega))
    (it (st (y := 2110+82944*t) (by omega))
    (it (st (y := 1055+41472*t) (by omega))
    (rfl)))))

theorem sym_hiB (t : ℕ) :
    shortcutStep^[15] (67481+2654208*t) = 1502+59049*t :=
  (it (st (y := 101222+3981312*t) (by omega))
    (it (st (y := 50611+1990656*t) (by omega))
    (it (st (y := 75917+2985984*t) (by omega))
    (it (st (y := 113876+4478976*t) (by omega))
    (it (st (y := 56938+2239488*t) (by omega))
    (it (st (y := 28469+1119744*t) (by omega))
    (it (st (y := 42704+1679616*t) (by omega))
    (it (st (y := 21352+839808*t) (by omega))
    (it (st (y := 10676+419904*t) (by omega))
    (it (st (y := 5338+209952*t) (by omega))
    (it (st (y := 2669+104976*t) (by omega))
    (it (st (y := 4004+157464*t) (by omega))
    (it (st (y := 2002+78732*t) (by omega))
    (it (st (y := 1001+39366*t) (by omega))
    (it (st (y := 1502+59049*t) (by omega))
    (rfl))))))))))))))))

theorem sym_hiC (t : ℕ) :
    shortcutStep^[13] (50633+1990656*t) = 1502+59049*t :=
  (it (st (y := 75950+2985984*t) (by omega))
    (it (st (y := 37975+1492992*t) (by omega))
    (it (st (y := 56963+2239488*t) (by omega))
    (it (st (y := 85445+3359232*t) (by omega))
    (it (st (y := 128168+5038848*t) (by omega))
    (it (st (y := 64084+2519424*t) (by omega))
    (it (st (y := 32042+1259712*t) (by omega))
    (it (st (y := 16021+629856*t) (by omega))
    (it (st (y := 24032+944784*t) (by omega))
    (it (st (y := 12016+472392*t) (by omega))
    (it (st (y := 6008+236196*t) (by omega))
    (it (st (y := 3004+118098*t) (by omega))
    (it (st (y := 1502+59049*t) (by omega))
    (rfl))))))))))))))

def SymmetricRay (B : ℕ) : Prop :=
  ∃ t : ℕ, B = 7498+294912*t ∧ TriplingMersenneSupport.S (5626+221184*t)

theorem symbolic_ray_covered (B : ℕ) (h : SymmetricRay B) : Covered 24 B := by
  obtain ⟨t,rfl,hs⟩ := h
  unfold Covered
  have lo : Meet 24 (7498+294912*t) (5626+221184*t) :=
    ⟨6,4,by decide,by decide,(sym_loB t).trans (sym_loC t).symm⟩
  have hi : Meet 24 (9*(5626+221184*t)-1) (9*(7498+294912*t)-1) := by
    rw [show 9*(5626+221184*t)-1=50633+1990656*t by omega,
        show 9*(7498+294912*t)-1=67481+2654208*t by omega]
    exact ⟨13,15,by decide,by decide,(sym_hiC t).trans (sym_hiB t).symm⟩
  exact Path.cons (Edge.ordinary lo)
    (Path.cons (Edge.up _ hs (by omega))
      (Path.cons (Edge.ordinary hi) (Path.nil _)))

#print axioms path_sound
#print axioms covered_step
#print axioms collatz_iff_stepOn_multigate
#print axioms root_sparse
#print axioms witness_path
#print axioms symbolic_ray_covered
end CollatzConjecture.MultiGatePath
