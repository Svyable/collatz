import PaidMach

/-! # Arm-2 S-visible gate: matching label (j = 24391) + arm-2 gate (j = 17587)

Label-preserving moves `D` (double), `H` (halve), `O` (odd step),
`P` (predecessor `(2x-1)/3`) all preserve an invariant label `P`
(`∀ n, P n ↔ P (collatzStep n)`): `H`/`O` are `collatzStep` itself,
`D`/`P` are its inverse branches. Hence any valid word transports
the label.

Results:
* `arm1_word` (uniform, all `j`): word `DDPDDDDPD` sends
  `56 + 81j` (arm 1) to `3178 + 4608j = B(j)`.
* `arm2_word` (uniform, `j = 8k + 7`): word `OHHPDDDDDPDPPDP` sends
  `4526 + 6561j` (arm 2) to `28601 + 41472j = 9 * B(j) - 1`.
  Validity holds exactly on the subclass `j ≡ 7 (mod 8)`
  (computational check, `arm2_verify.py`); `j = 24391 = 8 * 3048 + 7`
  is in it, `j = 17587 ≡ 3 (mod 8)` is not.
* `arm2_matching_24391`: at `j = 24391` both arms reach the paid
  pair `B = 112396906` / `9B - 1` with `B ∈ S` (gate-free
  certificate `G24391.lean`), gate cost `B < 8192 * 758679115`
  (parent rank, strict), old-model budget `1769481 * B` above it.
* `arm2_gate_17587`: at `j = 17587` arm 2 reaches, by the 26-move
  word `OHOHOHHHHOHOHHHODDPDDPDDPD`, the gate `c₂ = 48681370 ∈ S`
  (ray 0, `t = 338064`, source `194725479` survives; proved here),
  with `c₂ < 8192 * 547047499` strict and old budget above parent
  rank. This is an arm-2 S-gate crossing the old cut at the
  instance; it is not the same label as arm 1's `81044074`
  (no `A2`-to-`{81044074, 9 * 81044074 - 1}` path of length ≤ 68
  with values ≤ 10^14 exists in the move graph — meet-in-middle
  BFS, computational; see `OVERNIGHT6.md`).

Standalone check (machinery compiled):
  LEAN_PATH=. lean -DwarningAsError=true Arm2.lean
-/

namespace PaidCerts

theorem labelD {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    (x : ℕ) : P (2 * x) ↔ P x := by
  have h : collatzStep (2 * x) = x := by
    unfold collatzStep
    simp
  have h2 := hp (2 * x)
  rw [h] at h2
  exact h2

theorem labelH {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    (x : ℕ) (hx : x % 2 = 0) : P (x / 2) ↔ P x := by
  have h : collatzStep x = x / 2 := by
    unfold collatzStep
    simp [hx]
  rw [← h]
  exact (hp x).symm

theorem labelO {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    (x : ℕ) (hx : x % 2 = 1) : P ((3 * x + 1) / 2) ↔ P x := by
  have h : collatzStep x = (3 * x + 1) / 2 := by
    unfold collatzStep
    simp [show ¬ x % 2 = 0 by omega]
  rw [← h]
  exact (hp x).symm

theorem labelP {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    (x : ℕ) (hx : x % 3 = 2) : P ((2 * x - 1) / 3) ↔ P x := by
  have hyodd : ((2 * x - 1) / 3) % 2 = 1 := by omega
  have h : collatzStep ((2 * x - 1) / 3) = x := by
    unfold collatzStep
    simp [show ¬ ((2 * x - 1) / 3) % 2 = 0 by omega]
    omega
  have h2 := hp ((2 * x - 1) / 3)
  rw [h] at h2
  exact h2

/-- Arm 1, uniform: `DDPDDDDPD` transports `56 + 81j` to `B(j)`. -/
theorem arm1_word {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    (j : ℕ) : P (56 + 81 * j) ↔ P (3178 + 4608 * j) := by
  have step0 : P (56 + 81 * j) ↔ P (112 + 162 * j) := by
    have h := (labelD hp (56 + 81 * j)).symm
    rwa [show 2 * (56 + 81 * j) = 112 + 162 * j by omega] at h
  have step1 : P (112 + 162 * j) ↔ P (224 + 324 * j) := by
    have h := (labelD hp (112 + 162 * j)).symm
    rwa [show 2 * (112 + 162 * j) = 224 + 324 * j by omega] at h
  have step2 : P (224 + 324 * j) ↔ P (149 + 216 * j) := by
    have h := (labelP hp (224 + 324 * j) (by omega)).symm
    rwa [show (2 * (224 + 324 * j) - 1) / 3 = 149 + 216 * j by omega] at h
  have step3 : P (149 + 216 * j) ↔ P (298 + 432 * j) := by
    have h := (labelD hp (149 + 216 * j)).symm
    rwa [show 2 * (149 + 216 * j) = 298 + 432 * j by omega] at h
  have step4 : P (298 + 432 * j) ↔ P (596 + 864 * j) := by
    have h := (labelD hp (298 + 432 * j)).symm
    rwa [show 2 * (298 + 432 * j) = 596 + 864 * j by omega] at h
  have step5 : P (596 + 864 * j) ↔ P (1192 + 1728 * j) := by
    have h := (labelD hp (596 + 864 * j)).symm
    rwa [show 2 * (596 + 864 * j) = 1192 + 1728 * j by omega] at h
  have step6 : P (1192 + 1728 * j) ↔ P (2384 + 3456 * j) := by
    have h := (labelD hp (1192 + 1728 * j)).symm
    rwa [show 2 * (1192 + 1728 * j) = 2384 + 3456 * j by omega] at h
  have step7 : P (2384 + 3456 * j) ↔ P (1589 + 2304 * j) := by
    have h := (labelP hp (2384 + 3456 * j) (by omega)).symm
    rwa [show (2 * (2384 + 3456 * j) - 1) / 3 = 1589 + 2304 * j by omega] at h
  have step8 : P (1589 + 2304 * j) ↔ P (3178 + 4608 * j) := by
    have h := (labelD hp (1589 + 2304 * j)).symm
    rwa [show 2 * (1589 + 2304 * j) = 3178 + 4608 * j by omega] at h
  exact ((((((((step0.trans step1).trans step2).trans step3).trans step4).trans step5).trans step6).trans step7).trans step8)

set_option maxRecDepth 100000 in
/-- Arm 2, uniform on `j = 8k + 7`: `OHHPDDDDDPDPPDP` transports
`4526 + 6561 * (8k + 7)` to `28601 + 41472 * (8k + 7) = 9 * B - 1`. -/
theorem arm2_word {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    (k : ℕ) :
    P (4526 + 6561 * (8 * k + 7)) ↔ P (28601 + 41472 * (8 * k + 7)) := by
  have h1 : 4526 + 6561 * (8 * k + 7) = 50453 + 52488 * k := by omega
  have h2 : 28601 + 41472 * (8 * k + 7) = 318905 + 331776 * k := by omega
  rw [h1, h2]
  have step0 : P (50453 + 52488 * k) ↔ P (75680 + 78732 * k) := by
    have h := (labelO hp (50453 + 52488 * k) (by omega)).symm
    rwa [show (3 * (50453 + 52488 * k) + 1) / 2 = 75680 + 78732 * k by omega] at h
  have step1 : P (75680 + 78732 * k) ↔ P (37840 + 39366 * k) := by
    have h := (labelH hp (75680 + 78732 * k) (by omega)).symm
    rwa [show (75680 + 78732 * k) / 2 = 37840 + 39366 * k by omega] at h
  have step2 : P (37840 + 39366 * k) ↔ P (18920 + 19683 * k) := by
    have h := (labelH hp (37840 + 39366 * k) (by omega)).symm
    rwa [show (37840 + 39366 * k) / 2 = 18920 + 19683 * k by omega] at h
  have step3 : P (18920 + 19683 * k) ↔ P (12613 + 13122 * k) := by
    have h := (labelP hp (18920 + 19683 * k) (by omega)).symm
    rwa [show (2 * (18920 + 19683 * k) - 1) / 3 = 12613 + 13122 * k by omega] at h
  have step4 : P (12613 + 13122 * k) ↔ P (25226 + 26244 * k) := by
    have h := (labelD hp (12613 + 13122 * k)).symm
    rwa [show 2 * (12613 + 13122 * k) = 25226 + 26244 * k by omega] at h
  have step5 : P (25226 + 26244 * k) ↔ P (50452 + 52488 * k) := by
    have h := (labelD hp (25226 + 26244 * k)).symm
    rwa [show 2 * (25226 + 26244 * k) = 50452 + 52488 * k by omega] at h
  have step6 : P (50452 + 52488 * k) ↔ P (100904 + 104976 * k) := by
    have h := (labelD hp (50452 + 52488 * k)).symm
    rwa [show 2 * (50452 + 52488 * k) = 100904 + 104976 * k by omega] at h
  have step7 : P (100904 + 104976 * k) ↔ P (201808 + 209952 * k) := by
    have h := (labelD hp (100904 + 104976 * k)).symm
    rwa [show 2 * (100904 + 104976 * k) = 201808 + 209952 * k by omega] at h
  have step8 : P (201808 + 209952 * k) ↔ P (403616 + 419904 * k) := by
    have h := (labelD hp (201808 + 209952 * k)).symm
    rwa [show 2 * (201808 + 209952 * k) = 403616 + 419904 * k by omega] at h
  have step9 : P (403616 + 419904 * k) ↔ P (269077 + 279936 * k) := by
    have h := (labelP hp (403616 + 419904 * k) (by omega)).symm
    rwa [show (2 * (403616 + 419904 * k) - 1) / 3 = 269077 + 279936 * k by omega] at h
  have step10 : P (269077 + 279936 * k) ↔ P (538154 + 559872 * k) := by
    have h := (labelD hp (269077 + 279936 * k)).symm
    rwa [show 2 * (269077 + 279936 * k) = 538154 + 559872 * k by omega] at h
  have step11 : P (538154 + 559872 * k) ↔ P (358769 + 373248 * k) := by
    have h := (labelP hp (538154 + 559872 * k) (by omega)).symm
    rwa [show (2 * (538154 + 559872 * k) - 1) / 3 = 358769 + 373248 * k by omega] at h
  have step12 : P (358769 + 373248 * k) ↔ P (239179 + 248832 * k) := by
    have h := (labelP hp (358769 + 373248 * k) (by omega)).symm
    rwa [show (2 * (358769 + 373248 * k) - 1) / 3 = 239179 + 248832 * k by omega] at h
  have step13 : P (239179 + 248832 * k) ↔ P (478358 + 497664 * k) := by
    have h := (labelD hp (239179 + 248832 * k)).symm
    rwa [show 2 * (239179 + 248832 * k) = 478358 + 497664 * k by omega] at h
  have step14 : P (478358 + 497664 * k) ↔ P (318905 + 331776 * k) := by
    have h := (labelP hp (478358 + 497664 * k) (by omega)).symm
    rwa [show (2 * (478358 + 497664 * k) - 1) / 3 = 318905 + 331776 * k by omega] at h
  exact ((((((((((((((step0.trans step1).trans step2).trans step3).trans step4).trans step5).trans step6).trans step7).trans step8).trans step9).trans step10).trans step11).trans step12).trans step13).trans step14)

set_option maxRecDepth 100000 in
/-- Arm-2 matching label at `j = 24391 = 8 * 3048 + 7`: arm 2 reaches
`9 * 112396906 - 1`, arm 1 reaches `112396906`; gate cost below
parent rank `8192 * 758679115`, old budget above it. -/
theorem arm2_matching_24391 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) :
    (P (56 + 81 * 24391) ↔ P 112396906) ∧
    (P (4526 + 6561 * 24391) ↔ P (9 * 112396906 - 1)) ∧
    112396906 < 8192 * 758679115 ∧
    8192 * 758679115 < 1769481 * 112396906 := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · have h := arm1_word hp 24391
    show P (56 + 81 * 24391) ↔ P (3178 + 4608 * 24391)
    exact h
  · have h := arm2_word hp 3048
    rw [show 4526 + 6561 * 24391 = 4526 + 6561 * (8 * 3048 + 7) by omega,
      show 9 * 112396906 - 1 = 28601 + 41472 * (8 * 3048 + 7) by omega]
    exact h

set_option maxRecDepth 100000 in
theorem ray0_mem_arm2 : ((615, 576, 154, 144) : Nat × Nat × Nat × Nat) ∈ rays :=
  List.mem_of_getElem? (i := 0) (by rfl)

/-- `48681370 ∈ S` via ray 0 at `t = 338064` (source `194725479`). -/
theorem inS_c2_17587 : inS 48681370 = true := by
  have h : rayHits (615, 576, 154, 144) 48681370 = true := by
    unfold rayHits
    rw [List.any_eq_true]
    exact ⟨338064, List.mem_range.mpr (by decide), by decide⟩
  unfold inS
  rw [List.any_eq_true]
  exact ⟨_, ray0_mem_arm2, h⟩

/-- Arm-2 S-gate at `j = 17587`: the 26-move word transports arm 2
`4526 + 6561 * 17587 = 115392833` to the S-gate `48681370`, cost
strictly below parent rank `8192 * 547047499`, old budget above. -/
theorem arm2_gate_17587 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) :
    (P 115392833 ↔ P 48681370) ∧ inS 48681370 = true ∧
    48681370 < 8192 * 547047499 ∧
    8192 * 547047499 < 1769481 * 48681370 := by
  refine ⟨?_, inS_c2_17587, by decide, by decide⟩
  have step0 : P 115392833 ↔ P 173089250 := by
    have h := (labelO hp 115392833 (by decide)).symm
    rwa [show (3 * 115392833 + 1) / 2 = 173089250 by decide] at h
  have step1 : P 173089250 ↔ P 86544625 := by
    have h := (labelH hp 173089250 (by decide)).symm
    rwa [show 173089250 / 2 = 86544625 by decide] at h
  have step2 : P 86544625 ↔ P 129816938 := by
    have h := (labelO hp 86544625 (by decide)).symm
    rwa [show (3 * 86544625 + 1) / 2 = 129816938 by decide] at h
  have step3 : P 129816938 ↔ P 64908469 := by
    have h := (labelH hp 129816938 (by decide)).symm
    rwa [show 129816938 / 2 = 64908469 by decide] at h
  have step4 : P 64908469 ↔ P 97362704 := by
    have h := (labelO hp 64908469 (by decide)).symm
    rwa [show (3 * 64908469 + 1) / 2 = 97362704 by decide] at h
  have step5 : P 97362704 ↔ P 48681352 := by
    have h := (labelH hp 97362704 (by decide)).symm
    rwa [show 97362704 / 2 = 48681352 by decide] at h
  have step6 : P 48681352 ↔ P 24340676 := by
    have h := (labelH hp 48681352 (by decide)).symm
    rwa [show 48681352 / 2 = 24340676 by decide] at h
  have step7 : P 24340676 ↔ P 12170338 := by
    have h := (labelH hp 24340676 (by decide)).symm
    rwa [show 24340676 / 2 = 12170338 by decide] at h
  have step8 : P 12170338 ↔ P 6085169 := by
    have h := (labelH hp 12170338 (by decide)).symm
    rwa [show 12170338 / 2 = 6085169 by decide] at h
  have step9 : P 6085169 ↔ P 9127754 := by
    have h := (labelO hp 6085169 (by decide)).symm
    rwa [show (3 * 6085169 + 1) / 2 = 9127754 by decide] at h
  have step10 : P 9127754 ↔ P 4563877 := by
    have h := (labelH hp 9127754 (by decide)).symm
    rwa [show 9127754 / 2 = 4563877 by decide] at h
  have step11 : P 4563877 ↔ P 6845816 := by
    have h := (labelO hp 4563877 (by decide)).symm
    rwa [show (3 * 4563877 + 1) / 2 = 6845816 by decide] at h
  have step12 : P 6845816 ↔ P 3422908 := by
    have h := (labelH hp 6845816 (by decide)).symm
    rwa [show 6845816 / 2 = 3422908 by decide] at h
  have step13 : P 3422908 ↔ P 1711454 := by
    have h := (labelH hp 3422908 (by decide)).symm
    rwa [show 3422908 / 2 = 1711454 by decide] at h
  have step14 : P 1711454 ↔ P 855727 := by
    have h := (labelH hp 1711454 (by decide)).symm
    rwa [show 1711454 / 2 = 855727 by decide] at h
  have step15 : P 855727 ↔ P 1283591 := by
    have h := (labelO hp 855727 (by decide)).symm
    rwa [show (3 * 855727 + 1) / 2 = 1283591 by decide] at h
  have step16 : P 1283591 ↔ P 2567182 := by
    have h := (labelD hp 1283591).symm
    rwa [show 2 * 1283591 = 2567182 by decide] at h
  have step17 : P 2567182 ↔ P 5134364 := by
    have h := (labelD hp 2567182).symm
    rwa [show 2 * 2567182 = 5134364 by decide] at h
  have step18 : P 5134364 ↔ P 3422909 := by
    have h := (labelP hp 5134364 (by decide)).symm
    rwa [show (2 * 5134364 - 1) / 3 = 3422909 by decide] at h
  have step19 : P 3422909 ↔ P 6845818 := by
    have h := (labelD hp 3422909).symm
    rwa [show 2 * 3422909 = 6845818 by decide] at h
  have step20 : P 6845818 ↔ P 13691636 := by
    have h := (labelD hp 6845818).symm
    rwa [show 2 * 6845818 = 13691636 by decide] at h
  have step21 : P 13691636 ↔ P 9127757 := by
    have h := (labelP hp 13691636 (by decide)).symm
    rwa [show (2 * 13691636 - 1) / 3 = 9127757 by decide] at h
  have step22 : P 9127757 ↔ P 18255514 := by
    have h := (labelD hp 9127757).symm
    rwa [show 2 * 9127757 = 18255514 by decide] at h
  have step23 : P 18255514 ↔ P 36511028 := by
    have h := (labelD hp 18255514).symm
    rwa [show 2 * 18255514 = 36511028 by decide] at h
  have step24 : P 36511028 ↔ P 24340685 := by
    have h := (labelP hp 36511028 (by decide)).symm
    rwa [show (2 * 36511028 - 1) / 3 = 24340685 by decide] at h
  have step25 : P 24340685 ↔ P 48681370 := by
    have h := (labelD hp 24340685).symm
    rwa [show 2 * 24340685 = 48681370 by decide] at h
  exact (((((((((((((((((((((((((step0.trans step1).trans step2).trans step3).trans step4).trans step5).trans step6).trans step7).trans step8).trans step9).trans step10).trans step11).trans step12).trans step13).trans step14).trans step15).trans step16).trans step17).trans step18).trans step19).trans step20).trans step21).trans step22).trans step23).trans step24).trans step25)

end PaidCerts

#print axioms PaidCerts.arm1_word
#print axioms PaidCerts.arm2_word
#print axioms PaidCerts.arm2_matching_24391
#print axioms PaidCerts.inS_c2_17587
#print axioms PaidCerts.arm2_gate_17587
