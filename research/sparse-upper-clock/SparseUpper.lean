import Lean
namespace CollatzSparseUpper

def step (n : Nat) : Nat := if n%2=0 then n/2 else (3*n+1)/2
def iter : Nat → Nat → Nat
  | 0,n => n
  | k+1,n => iter k (step n)

theorem climb (j h u : Nat) (hu : 0 < u) :
    iter j (2^(j+h)*u-1) = 3^j*2^h*u-1 := by
  induction j generalizing u with
  | zero => simp [iter]
  | succ j ih =>
    have he : 2^(j+1+h)*u = 2*(2^(j+h)*u) := by
      rw [show j+1+h=(j+h)+1 by omega, Nat.pow_succ]
      ac_rfl
    have hp : 0 < 2^(j+h)*u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
    have hs : step (2*(2^(j+h)*u)-1)=3*(2^(j+h)*u)-1 := by
      unfold step
      split <;> omega
    rw [iter, he, hs, show 3*(2^(j+h)*u)=2^(j+h)*(3*u) by ac_rfl]
    rw [ih (3*u) (by omega), Nat.pow_succ]
    congr 1
    ac_rfl

theorem mersenne_noDrop (e j : Nat) (hj : j ≤ e) :
    2^e-1 ≤ iter j (2^e-1) := by
  have he : j+(e-j)=e := by omega
  have hm := climb j (e-j) 1 (by decide)
  rw [he, Nat.mul_one, Nat.mul_one] at hm
  rw [hm]
  have h : (2:Nat)^j ≤ 3^j := Nat.pow_le_pow_left (by decide) _
  have hh : (2:Nat)^e = 2^j * 2^(e-j) := by
    calc
      _ = 2^(j+(e-j)) := congrArg (fun k : Nat => 2^k) he.symm
      _ = _ := Nat.pow_add 2 j (e-j)
  rw [hh]
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ h) 1

def B (t : Nat) : Nat := 10+144*(1045+1024*t)
def source (t : Nat) : Nat := 507903+497664*t

theorem source_ray (q : Nat) : ∃ t, 2^(34+162*q)=507904+497664*t := by
  induction q with
  | zero => exact ⟨34520, by decide⟩
  | succ q ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨5966294749926978168140145489936431092587181410008+5846006549323611672814739330865132078623730171904*t, ?_⟩
    rw [show 34+162*(q+1)=(34+162*q)+162 by omega, Nat.pow_add, ht]
    change (507904+497664*t)*5846006549323611672814739330865132078623730171904=507904+497664*(5966294749926978168140145489936431092587181410008+5846006549323611672814739330865132078623730171904*t)
    omega

theorem upper_prefix (t : Nat) :
    iter 2 (9*B t-1)=2*source t+1 := by
  have a : step (9*B t-1)=((27*B t-2)/2) := by
    unfold step B
    split <;> omega
  have b : step ((27*B t-2)/2)=2*source t+1 := by
    unfold step B source
    split <;> omega
  simp only [iter, a, b]

theorem iter_append (i j n : Nat) : iter (i+j) n=iter j (iter i n) := by
  induction i generalizing n with
  | zero => simp [iter]
  | succ i ih =>
    rw [show i+1+j=(i+j)+1 by omega, iter, iter, ih]

/-- On exact request row 12172, both source pruning and a long unpaid upper block follow
from the same powers of two. Upstream sparse inclusion uses the separately checked row pin. -/
theorem sparse_upper_family (q : Nat) :
    ∃ t, (∀ i ≤ (34+162*q), source t ≤ iter i (source t)) ∧
      (∀ j ≤ (35+162*q), B t < iter (2+j) (9*B t-1)) := by
  obtain ⟨t, ht⟩ := source_ray q
  have hn : source t=2^(34+162*q)-1 := by
    unfold source
    omega
  have he : 2*source t+1=2^(35+162*q)-1 := by
    rw [show 35+162*q=(34+162*q)+1 by omega, Nat.pow_succ, ht]
    unfold source
    omega
  have b : B t<2^(35+162*q)-1 := by
    rw [← he]
    unfold B source
    omega
  refine ⟨t, ?_, ?_⟩
  · intro i hi
    rw [hn]
    exact mersenne_noDrop _ _ hi
  · intro j hj
    rw [iter_append, upper_prefix, he]
    exact Nat.lt_of_lt_of_le b (mersenne_noDrop _ _ hj)

theorem no_uniform_sparse_forward_clock (q : Nat) :
    ∃ t, (∀ i ≤ (34+162*q), source t ≤ iter i (source t)) ∧
      (∀ j ≤ (37+162*q), B t < iter j (9*B t-1)) := by
  obtain ⟨t, sourceOk, upperOk⟩ := sparse_upper_family q
  refine ⟨t, sourceOk, ?_⟩
  intro j hj
  cases j with
  | zero =>
    unfold iter B
    omega
  | succ j =>
    cases j with
    | zero =>
      simp only [iter]
      unfold step B
      split <;> omega
    | succ j => simpa only [show j+1+1=2+j by omega] using upperOk j (by omega)

#print axioms climb
#print axioms source_ray
#print axioms sparse_upper_family
#print axioms no_uniform_sparse_forward_clock
end CollatzSparseUpper
