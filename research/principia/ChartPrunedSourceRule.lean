import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

/-! Independent adapter from contracting affine charts to the sparse
source rule and a freshly constructed rank. Pinned upstream:
11eed2df36508618af4ec2a3df933af752e8d6d2.
No claim that the remaining comparison callback holds. -/

namespace CollatzConjecture.ChartPrunedSourceRule
open TriplingOneFamilySparseRequests

private theorem stepEq {x y : ℕ}
    (h : (x%2=0 ∧ 2*y=x) ∨ (x%2=1 ∧ 2*y=3*x+1)) :
    shortcutStep x = y := by
  unfold shortcutStep
  split_ifs <;> omega

private theorem iterStep {n x y z : ℕ} (h : shortcutStep x = y)
    (h' : shortcutStep^[n] y = z) : shortcutStep^[n+1] x = z := by
  rw [Function.iterate_succ_apply, h, h']

private theorem iterLabel {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (a x : ℕ) :
    P x ↔ P (shortcutStep^[a] x) :=
  OneFamilyChainEndToEnd.label_iterate hp a x

/-- A source chart is stronger than a finite forward descent test: two
arbitrary clocks may witness its strictly smaller positive companion. -/
def ContractingSource (a s : ℕ) : Prop :=
  ∀ t, ∃ y, 0 < y ∧ y < a+s*t ∧
    ∃ i j, shortcutStep^[i] (a+s*t) = shortcutStep^[j] y

theorem chart_descent {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {a s : ℕ}
    (h : ContractingSource a s) (t : ℕ) :
    ∃ y, 0<y ∧ y<a+s*t ∧ (P (a+s*t) ↔ P y) := by
  obtain ⟨y,py,lt,i,j,eq⟩ := h t
  have hi := iterLabel hp i (a+s*t)
  rw [eq] at hi
  exact ⟨y,py,lt,hi.trans (iterLabel hp j y).symm⟩

private theorem walk0 (t : ℕ) :
    shortcutStep^[12] (1936287 + 995328 * t) = (1033853 + 531441 * t) :=
  iterStep (n := 11) (stepEq (x := (1936287 + 995328 * t)) (y := (2904431 + 1492992 * t)) (by omega))
    (iterStep (n := 10) (stepEq (x := (2904431 + 1492992 * t)) (y := (4356647 + 2239488 * t)) (by omega))
    (iterStep (n := 9) (stepEq (x := (4356647 + 2239488 * t)) (y := (6534971 + 3359232 * t)) (by omega))
    (iterStep (n := 8) (stepEq (x := (6534971 + 3359232 * t)) (y := (9802457 + 5038848 * t)) (by omega))
    (iterStep (n := 7) (stepEq (x := (9802457 + 5038848 * t)) (y := (14703686 + 7558272 * t)) (by omega))
    (iterStep (n := 6) (stepEq (x := (14703686 + 7558272 * t)) (y := (7351843 + 3779136 * t)) (by omega))
    (iterStep (n := 5) (stepEq (x := (7351843 + 3779136 * t)) (y := (11027765 + 5668704 * t)) (by omega))
    (iterStep (n := 4) (stepEq (x := (11027765 + 5668704 * t)) (y := (16541648 + 8503056 * t)) (by omega))
    (iterStep (n := 3) (stepEq (x := (16541648 + 8503056 * t)) (y := (8270824 + 4251528 * t)) (by omega))
    (iterStep (n := 2) (stepEq (x := (8270824 + 4251528 * t)) (y := (4135412 + 2125764 * t)) (by omega))
    (iterStep (n := 1) (stepEq (x := (4135412 + 2125764 * t)) (y := (2067706 + 1062882 * t)) (by omega))
    (iterStep (n := 0) (stepEq (x := (2067706 + 1062882 * t)) (y := (1033853 + 531441 * t)) (by omega))
    (rfl))))))))))))

private theorem walk1 (t : ℕ) :
    shortcutStep^[12] (1435839 + 995328 * t) = (766646 + 531441 * t) :=
  iterStep (n := 11) (stepEq (x := (1435839 + 995328 * t)) (y := (2153759 + 1492992 * t)) (by omega))
    (iterStep (n := 10) (stepEq (x := (2153759 + 1492992 * t)) (y := (3230639 + 2239488 * t)) (by omega))
    (iterStep (n := 9) (stepEq (x := (3230639 + 2239488 * t)) (y := (4845959 + 3359232 * t)) (by omega))
    (iterStep (n := 8) (stepEq (x := (4845959 + 3359232 * t)) (y := (7268939 + 5038848 * t)) (by omega))
    (iterStep (n := 7) (stepEq (x := (7268939 + 5038848 * t)) (y := (10903409 + 7558272 * t)) (by omega))
    (iterStep (n := 6) (stepEq (x := (10903409 + 7558272 * t)) (y := (16355114 + 11337408 * t)) (by omega))
    (iterStep (n := 5) (stepEq (x := (16355114 + 11337408 * t)) (y := (8177557 + 5668704 * t)) (by omega))
    (iterStep (n := 4) (stepEq (x := (8177557 + 5668704 * t)) (y := (12266336 + 8503056 * t)) (by omega))
    (iterStep (n := 3) (stepEq (x := (12266336 + 8503056 * t)) (y := (6133168 + 4251528 * t)) (by omega))
    (iterStep (n := 2) (stepEq (x := (6133168 + 4251528 * t)) (y := (3066584 + 2125764 * t)) (by omega))
    (iterStep (n := 1) (stepEq (x := (3066584 + 2125764 * t)) (y := (1533292 + 1062882 * t)) (by omega))
    (iterStep (n := 0) (stepEq (x := (1533292 + 1062882 * t)) (y := (766646 + 531441 * t)) (by omega))
    (rfl))))))))))))

private theorem walk2 (t : ℕ) :
    shortcutStep^[12] (1100703 + 995328 * t) = (587705 + 531441 * t) :=
  iterStep (n := 11) (stepEq (x := (1100703 + 995328 * t)) (y := (1651055 + 1492992 * t)) (by omega))
    (iterStep (n := 10) (stepEq (x := (1651055 + 1492992 * t)) (y := (2476583 + 2239488 * t)) (by omega))
    (iterStep (n := 9) (stepEq (x := (2476583 + 2239488 * t)) (y := (3714875 + 3359232 * t)) (by omega))
    (iterStep (n := 8) (stepEq (x := (3714875 + 3359232 * t)) (y := (5572313 + 5038848 * t)) (by omega))
    (iterStep (n := 7) (stepEq (x := (5572313 + 5038848 * t)) (y := (8358470 + 7558272 * t)) (by omega))
    (iterStep (n := 6) (stepEq (x := (8358470 + 7558272 * t)) (y := (4179235 + 3779136 * t)) (by omega))
    (iterStep (n := 5) (stepEq (x := (4179235 + 3779136 * t)) (y := (6268853 + 5668704 * t)) (by omega))
    (iterStep (n := 4) (stepEq (x := (6268853 + 5668704 * t)) (y := (9403280 + 8503056 * t)) (by omega))
    (iterStep (n := 3) (stepEq (x := (9403280 + 8503056 * t)) (y := (4701640 + 4251528 * t)) (by omega))
    (iterStep (n := 2) (stepEq (x := (4701640 + 4251528 * t)) (y := (2350820 + 2125764 * t)) (by omega))
    (iterStep (n := 1) (stepEq (x := (2350820 + 2125764 * t)) (y := (1175410 + 1062882 * t)) (by omega))
    (iterStep (n := 0) (stepEq (x := (1175410 + 1062882 * t)) (y := (587705 + 531441 * t)) (by omega))
    (rfl))))))))))))

private theorem walk3 (t : ℕ) :
    shortcutStep^[13] (8074143 + 5971968 * t) = (6466609 + 4782969 * t) :=
  iterStep (n := 12) (stepEq (x := (8074143 + 5971968 * t)) (y := (12111215 + 8957952 * t)) (by omega))
    (iterStep (n := 11) (stepEq (x := (12111215 + 8957952 * t)) (y := (18166823 + 13436928 * t)) (by omega))
    (iterStep (n := 10) (stepEq (x := (18166823 + 13436928 * t)) (y := (27250235 + 20155392 * t)) (by omega))
    (iterStep (n := 9) (stepEq (x := (27250235 + 20155392 * t)) (y := (40875353 + 30233088 * t)) (by omega))
    (iterStep (n := 8) (stepEq (x := (40875353 + 30233088 * t)) (y := (61313030 + 45349632 * t)) (by omega))
    (iterStep (n := 7) (stepEq (x := (61313030 + 45349632 * t)) (y := (30656515 + 22674816 * t)) (by omega))
    (iterStep (n := 6) (stepEq (x := (30656515 + 22674816 * t)) (y := (45984773 + 34012224 * t)) (by omega))
    (iterStep (n := 5) (stepEq (x := (45984773 + 34012224 * t)) (y := (68977160 + 51018336 * t)) (by omega))
    (iterStep (n := 4) (stepEq (x := (68977160 + 51018336 * t)) (y := (34488580 + 25509168 * t)) (by omega))
    (iterStep (n := 3) (stepEq (x := (34488580 + 25509168 * t)) (y := (17244290 + 12754584 * t)) (by omega))
    (iterStep (n := 2) (stepEq (x := (17244290 + 12754584 * t)) (y := (8622145 + 6377292 * t)) (by omega))
    (iterStep (n := 1) (stepEq (x := (8622145 + 6377292 * t)) (y := (12933218 + 9565938 * t)) (by omega))
    (iterStep (n := 0) (stepEq (x := (12933218 + 9565938 * t)) (y := (6466609 + 4782969 * t)) (by omega))
    (rfl)))))))))))))

private theorem walk4 (t : ℕ) :
    shortcutStep^[4] (25460763 + 17915904 * t) = (42965039 + 30233088 * t) :=
  iterStep (n := 3) (stepEq (x := (25460763 + 17915904 * t)) (y := (38191145 + 26873856 * t)) (by omega))
    (iterStep (n := 2) (stepEq (x := (38191145 + 26873856 * t)) (y := (57286718 + 40310784 * t)) (by omega))
    (iterStep (n := 1) (stepEq (x := (57286718 + 40310784 * t)) (y := (28643359 + 20155392 * t)) (by omega))
    (iterStep (n := 0) (stepEq (x := (28643359 + 20155392 * t)) (y := (42965039 + 30233088 * t)) (by omega))
    (rfl))))

private theorem walk5 (t : ℕ) :
    shortcutStep^[15] (23842543 + 16777216 * t) = (42965039 + 30233088 * t) :=
  iterStep (n := 14) (stepEq (x := (23842543 + 16777216 * t)) (y := (35763815 + 25165824 * t)) (by omega))
    (iterStep (n := 13) (stepEq (x := (35763815 + 25165824 * t)) (y := (53645723 + 37748736 * t)) (by omega))
    (iterStep (n := 12) (stepEq (x := (53645723 + 37748736 * t)) (y := (80468585 + 56623104 * t)) (by omega))
    (iterStep (n := 11) (stepEq (x := (80468585 + 56623104 * t)) (y := (120702878 + 84934656 * t)) (by omega))
    (iterStep (n := 10) (stepEq (x := (120702878 + 84934656 * t)) (y := (60351439 + 42467328 * t)) (by omega))
    (iterStep (n := 9) (stepEq (x := (60351439 + 42467328 * t)) (y := (90527159 + 63700992 * t)) (by omega))
    (iterStep (n := 8) (stepEq (x := (90527159 + 63700992 * t)) (y := (135790739 + 95551488 * t)) (by omega))
    (iterStep (n := 7) (stepEq (x := (135790739 + 95551488 * t)) (y := (203686109 + 143327232 * t)) (by omega))
    (iterStep (n := 6) (stepEq (x := (203686109 + 143327232 * t)) (y := (305529164 + 214990848 * t)) (by omega))
    (iterStep (n := 5) (stepEq (x := (305529164 + 214990848 * t)) (y := (152764582 + 107495424 * t)) (by omega))
    (iterStep (n := 4) (stepEq (x := (152764582 + 107495424 * t)) (y := (76382291 + 53747712 * t)) (by omega))
    (iterStep (n := 3) (stepEq (x := (76382291 + 53747712 * t)) (y := (114573437 + 80621568 * t)) (by omega))
    (iterStep (n := 2) (stepEq (x := (114573437 + 80621568 * t)) (y := (171860156 + 120932352 * t)) (by omega))
    (iterStep (n := 1) (stepEq (x := (171860156 + 120932352 * t)) (y := (85930078 + 60466176 * t)) (by omega))
    (iterStep (n := 0) (stepEq (x := (85930078 + 60466176 * t)) (y := (42965039 + 30233088 * t)) (by omega))
    (rfl)))))))))))))))

theorem chart0 : ContractingSource 1936287 995328 := by
  intro t
  exact ⟨(1033853 + 531441 * t), by omega, by omega, 12, 0, walk0 t⟩

theorem chart1 : ContractingSource 1435839 995328 := by
  intro t
  exact ⟨(766646 + 531441 * t), by omega, by omega, 12, 0, walk1 t⟩

theorem chart2 : ContractingSource 1100703 995328 := by
  intro t
  exact ⟨(587705 + 531441 * t), by omega, by omega, 12, 0, walk2 t⟩

theorem chart3 : ContractingSource 8074143 5971968 := by
  intro t
  exact ⟨(6466609 + 4782969 * t), by omega, by omega, 13, 0, walk3 t⟩

theorem chart4 : ContractingSource 25460763 17915904 := by
  intro t
  refine ⟨23842543+16777216*t, by omega, by omega, 4, 15, ?_⟩
  rw [walk4, walk5]

/-- Source-pair predicate; remove all matching occurrences, not just a
chosen parent. Five source charts account for eleven canonical rows. -/
def covered (r : RequestRay) : Bool :=
  decide ((r.sourceBase=1936287 ∧ r.sourceStride=995328) ∨
    (r.sourceBase=1435839 ∧ r.sourceStride=995328) ∨
    (r.sourceBase=1100703 ∧ r.sourceStride=995328) ∨
    (r.sourceBase=8074143 ∧ r.sourceStride=5971968) ∨
    (r.sourceBase=25460763 ∧ r.sourceStride=17915904))

theorem covered_sound {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (r : RequestRay)
    (hc : covered r = true) (t : ℕ) :
    ∃ y, 0<y ∧ y<source r t ∧ (P (source r t) ↔ P y) := by
  unfold covered at hc
  have h := of_decide_eq_true hc
  change (r.sourceBase=1936287 ∧ r.sourceStride=995328) ∨
    (r.sourceBase=1435839 ∧ r.sourceStride=995328) ∨
    (r.sourceBase=1100703 ∧ r.sourceStride=995328) ∨
    (r.sourceBase=8074143 ∧ r.sourceStride=5971968) ∨
    (r.sourceBase=25460763 ∧ r.sourceStride=17915904) at h
  rcases h with h | h | h | h | h
  · simpa only [source,h.1,h.2] using chart_descent hp chart0 t
  · simpa only [source,h.1,h.2] using chart_descent hp chart1 t
  · simpa only [source,h.1,h.2] using chart_descent hp chart2 t
  · simpa only [source,h.1,h.2] using chart_descent hp chart3 t
  · simpa only [source,h.1,h.2] using chart_descent hp chart4 t

/-- General adapter: any certified source-side Boolean pruner preserves
the raw source rule, for ANY request table. -/
def retain (prune : RequestRay → Bool) (rays : List RequestRay) :
    List RequestRay := rays.filter (fun r => !prune r)

theorem sourceRule_retain {rays : List RequestRay} {prune : RequestRay → Bool}
    (raw : SourceRule rays)
    (sound : ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) →
      ∀ r, prune r = true → ∀ t,
        ∃ y, 0<y ∧ y<source r t ∧ (P (source r t) ↔ P y)) :
    SourceRule (retain prune rays) := by
  intro P hp n hn hyp
  classical
  by_cases h : ∃ r∈rays, ∃ t, source r t=n ∧ prune r=true
  · obtain ⟨r,_,t,src,pr⟩ := h
    simpa only [src] using sound P hp r pr t
  · apply raw P hp n hn
    intro r mem t src
    have hc : prune r = false := by
      cases test : prune r with
      | false => rfl
      | true => exact False.elim (h ⟨r,mem,t,src,test⟩)
    apply hyp r ?_ t src
    exact List.mem_filter.mpr ⟨mem, by simp [hc]⟩

theorem bounds_retain {rays : List RequestRay} {prune : RequestRay → Bool} {K : ℕ}
    (bounds : RayBounds rays K) : RayBounds (retain prune rays) K := by
  intro r mem
  exact bounds r (List.mem_filter.mp mem).1

def prunedRequests : List RequestRay :=
  retain covered TriplingMersenneSupport.paperRequests

theorem pruned_sourceRule : SourceRule prunedRequests :=
  sourceRule_retain OneFamilyPaperSourceRule.sourceRule_paperRequests
    (fun _ hp r hc t => covered_sound hp r hc t)

theorem pruned_bounds : RayBounds prunedRequests 196609 :=
  bounds_retain OneFamilyPaperRequestBounds.paper_ray_bounds

def S' (c : ℕ) : Prop := sparse Nat.size prunedRequests c = true
abbrev V' : ℕ → ℕ := rank Nat.size prunedRequests 196609

/-- The new rank is recomputed on the retained table, not inherited
silently from the old table. -/
def StepOnPruned : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
    ∀ B, 0<B → S' B → TriplingAgreementBelowWith V' P B → Q P B

theorem pruned_sparse_subset {c : ℕ} (h : S' c) :
    TriplingMersenneSupport.S c := by
  obtain ⟨r,mem,t,stride,eq,profile,live⟩ := sparse_iff.mp h
  exact sparse_iff.mpr ⟨r,(List.mem_filter.mp mem).1,t,stride,eq,profile,live⟩

theorem pruned_constant (step : StepOnPruned) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (n : ℕ) (pn : 0<n) :
    P n ↔ P 1 := by
  apply constant_of_sparse (fuel := Nat.size) (rays := prunedRequests)
    pruned_sourceRule pruned_bounds hp ?_ n pn
  intro c pc hc
  apply agreement (fuel := Nat.size) (rays := prunedRequests)
    pruned_sourceRule pruned_bounds hp
    (fun B pB hB below => step P hp B pB hB below) pc
  have hprof := sparse_profile hc
  omega

/-- The correct end-to-end direction, and converse. No claim that
StepOnPruned has been proved. -/
theorem collatz_iff_stepOnPruned :
    (∀ n, 0<n → ReachesOne n) ↔ StepOnPruned := by
  constructor
  · intro h P hp B pB _ _
    obtain ⟨a,ha⟩ := (reachesOne_iff_shortcut B).mp (h B pB)
    obtain ⟨b,hb⟩ := (reachesOne_iff_shortcut (9*B-1)).mp (h _ (by omega))
    have l := iterLabel hp a B
    have r := iterLabel hp b (9*B-1)
    rw [ha] at l
    rw [hb] at r
    exact l.trans r.symm
  · intro step n pn
    exact (pruned_constant step OneFamilyChainEndToEnd.reachesOne_shortcut_invariant n pn).mpr
      ((reachesOne_iff_shortcut 1).mpr ⟨0,rfl⟩)

#print axioms chart_descent
#print axioms chart0
#print axioms chart1
#print axioms chart2
#print axioms chart3
#print axioms chart4
#print axioms covered_sound
#print axioms sourceRule_retain
#print axioms bounds_retain
#print axioms pruned_sourceRule
#print axioms pruned_bounds
#print axioms pruned_sparse_subset
#print axioms pruned_constant
#print axioms collatz_iff_stepOnPruned

end CollatzConjecture.ChartPrunedSourceRule
