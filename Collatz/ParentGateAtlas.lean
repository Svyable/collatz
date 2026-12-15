import Collatz.DirectedPriceWallet

/-!
# Strictly smaller PP-0008 gate charts

The price-wallet obstruction applies to the multiplication price, not
automatically to PP-0008's parent rank z. Here a paid gate at w has
w < z, w = 2 mod 3, and endpoint 6*w+1, which may be above z.
The two ordinary arms are independently checked; the paid implication
is used forward only. No paid gate is silently declared an orbit edge.

A finite affine search produces eighteen disjoint full parameter rays,
covering 29 of 256 index residues k for z=2+3*k. This is coverage by
this atlas, not a claim of historical novelty or of new Residual11
coverage. It does not establish an actual disconnected orbit class.
The remaining gate hypotheses are explicit. Exact-head CI is required.
-/
namespace Collatz.ParentGateAtlas

open DirectedPriceWallet

/-- Parent rank, not the value of the upper endpoint. -/
def LowerBridge (B a b : ℕ) : Prop :=
  0 < a ∧ a < B ∧ a % 3 = 2 ∧ b = 6*a+1

/-- An exact two-arm contraction chart. Both ordinary paths can use
different clocks. This is not a claim that z and 6*z+1 already meet. -/
def Reduces (z w : ℕ) : Prop :=
  0 < w ∧ w < z ∧ w % 3 = 2 ∧
    Ordinary collatzStep z w ∧ Ordinary collatzStep (6*w+1) (6*z+1)

theorem transport {P : ℕ → Prop} (hp : DefectBridge.Invariant P)
    {z w : ℕ} (h : Reduces z w) :
    DefectBridge.Bridge P z ↔ DefectBridge.Bridge P w := by
  obtain ⟨_,_,_,hl,hr⟩ := h
  have a := ordinary_sound hp hl
  have b := ordinary_sound hp hr
  unfold DefectBridge.Bridge
  exact ⟨fun hz hw => b.mpr (hz (a.mpr hw)),
    fun hw hz => b.mp (hw (a.mp hz))⟩

theorem one_gate_path {z w : ℕ} (h : Reduces z w) :
    Path collatzStep (LowerBridge z) z (6*z+1) := by
  obtain ⟨pos,lt,mod,hl,hr⟩ := h
  exact Path.ordinary
    (Path.gate (Path.ordinary (DirectedPriceWallet.Path.refl z) hl) ⟨pos,lt,mod,rfl⟩) hr

private theorem meet {a b x i j : ℕ}
    (hl : collatzStep^[i] a = x) (hr : collatzStep^[j] b = x) :
    Ordinary collatzStep a b := by
  have ha := ordinary_iter collatzStep i a
  have hb := ordinary_iter collatzStep j b
  rw [hl] at ha
  rw [hr] at hb
  exact PaidConnectivity.Reach.trans ha (PaidConnectivity.Reach.symm hb)

private theorem iterStep {n x y z : ℕ}
    (h : collatzStep x = y) (h' : collatzStep^[n] y = z) :
    collatzStep^[n+1] x = z := by
  rw [Function.iterate_succ_apply, h, h']

private theorem ray_6_29_L (t : ℕ) :
    collatzStep^[6] (89 + 192*t) = 38 + 81*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (89 + 192*t) = 134 + 288*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (134 + 288*t) = 67 + 144*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (67 + 144*t) = 101 + 216*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (101 + 216*t) = 152 + 324*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (152 + 324*t) = 76 + 162*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (76 + 162*t) = 38 + 81*t) (rfl)))))))

private theorem ray_6_29_W (t : ℕ) :
    collatzStep^[2] (50 + 108*t) = 38 + 81*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (50 + 108*t) = 25 + 54*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (25 + 54*t) = 38 + 81*t) (rfl)))

private theorem ray_6_29_R (t : ℕ) :
    collatzStep^[5] (535 + 1152*t) = 452 + 972*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (535 + 1152*t) = 803 + 1728*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (803 + 1728*t) = 1205 + 2592*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1205 + 2592*t) = 1808 + 3888*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1808 + 3888*t) = 904 + 1944*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (904 + 1944*t) = 452 + 972*t) (rfl))))))

private theorem ray_6_29_Q (t : ℕ) :
    collatzStep^[1] (301 + 648*t) = 452 + 972*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (301 + 648*t) = 452 + 972*t) (rfl))

theorem ray_6_29 (t : ℕ) : Reduces (89 + 192*t) (50 + 108*t) := by
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · exact meet (ray_6_29_L t) (ray_6_29_W t)
  · rw [show 6*(50 + 108*t)+1 = 301 + 648*t by omega,
      show 6*(89 + 192*t)+1 = 535 + 1152*t by omega]
    exact meet (ray_6_29_Q t) (ray_6_29_R t)

private theorem ray_6_59_L (t : ℕ) :
    collatzStep^[4] (179 + 192*t) = 101 + 108*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (179 + 192*t) = 269 + 288*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (269 + 288*t) = 404 + 432*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (404 + 432*t) = 202 + 216*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (202 + 216*t) = 101 + 108*t) (rfl)))))

private theorem ray_6_59_W (t : ℕ) :
    collatzStep^[2] (134 + 144*t) = 101 + 108*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (134 + 144*t) = 67 + 72*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (67 + 72*t) = 101 + 108*t) (rfl)))

private theorem ray_6_59_R (t : ℕ) :
    collatzStep^[7] (1075 + 1152*t) = 227 + 243*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1075 + 1152*t) = 1613 + 1728*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1613 + 1728*t) = 2420 + 2592*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2420 + 2592*t) = 1210 + 1296*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1210 + 1296*t) = 605 + 648*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (605 + 648*t) = 908 + 972*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (908 + 972*t) = 454 + 486*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (454 + 486*t) = 227 + 243*t) (rfl))))))))

private theorem ray_6_59_Q (t : ℕ) :
    collatzStep^[5] (805 + 864*t) = 227 + 243*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (805 + 864*t) = 1208 + 1296*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1208 + 1296*t) = 604 + 648*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (604 + 648*t) = 302 + 324*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (302 + 324*t) = 151 + 162*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (151 + 162*t) = 227 + 243*t) (rfl))))))

theorem ray_6_59 (t : ℕ) : Reduces (179 + 192*t) (134 + 144*t) := by
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · exact meet (ray_6_59_L t) (ray_6_59_W t)
  · rw [show 6*(134 + 144*t)+1 = 805 + 864*t by omega,
      show 6*(179 + 192*t)+1 = 1075 + 1152*t by omega]
    exact meet (ray_6_59_Q t) (ray_6_59_R t)

private theorem ray_7_16_L (t : ℕ) :
    collatzStep^[7] (50 + 384*t) = 11 + 81*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (50 + 384*t) = 25 + 192*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (25 + 192*t) = 38 + 288*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (38 + 288*t) = 19 + 144*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (19 + 144*t) = 29 + 216*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (29 + 216*t) = 44 + 324*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (44 + 324*t) = 22 + 162*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (22 + 162*t) = 11 + 81*t) (rfl))))))))

private theorem ray_7_16_W (t : ℕ) :
    collatzStep^[2] (14 + 108*t) = 11 + 81*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (14 + 108*t) = 7 + 54*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (7 + 54*t) = 11 + 81*t) (rfl)))

private theorem ray_7_16_R (t : ℕ) :
    collatzStep^[5] (301 + 2304*t) = 85 + 648*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (301 + 2304*t) = 452 + 3456*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (452 + 3456*t) = 226 + 1728*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (226 + 1728*t) = 113 + 864*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (113 + 864*t) = 170 + 1296*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (170 + 1296*t) = 85 + 648*t) (rfl))))))

private theorem ray_7_16_Q (t : ℕ) :
    collatzStep^[0] (85 + 648*t) = 85 + 648*t :=
  (rfl)

theorem ray_7_16 (t : ℕ) : Reduces (50 + 384*t) (14 + 108*t) := by
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · exact meet (ray_7_16_L t) (ray_7_16_W t)
  · rw [show 6*(14 + 108*t)+1 = 85 + 648*t by omega,
      show 6*(50 + 384*t)+1 = 301 + 2304*t by omega]
    exact meet (ray_7_16_Q t) (ray_7_16_R t)

private theorem ray_7_76_L (t : ℕ) :
    collatzStep^[5] (230 + 384*t) = 65 + 108*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (230 + 384*t) = 115 + 192*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (115 + 192*t) = 173 + 288*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (173 + 288*t) = 260 + 432*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (260 + 432*t) = 130 + 216*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (130 + 216*t) = 65 + 108*t) (rfl))))))

private theorem ray_7_76_W (t : ℕ) :
    collatzStep^[2] (86 + 144*t) = 65 + 108*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (86 + 144*t) = 43 + 72*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (43 + 72*t) = 65 + 108*t) (rfl)))

private theorem ray_7_76_R (t : ℕ) :
    collatzStep^[8] (1381 + 2304*t) = 146 + 243*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1381 + 2304*t) = 2072 + 3456*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2072 + 3456*t) = 1036 + 1728*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1036 + 1728*t) = 518 + 864*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (518 + 864*t) = 259 + 432*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (259 + 432*t) = 389 + 648*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (389 + 648*t) = 584 + 972*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (584 + 972*t) = 292 + 486*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (292 + 486*t) = 146 + 243*t) (rfl)))))))))

private theorem ray_7_76_Q (t : ℕ) :
    collatzStep^[5] (517 + 864*t) = 146 + 243*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (517 + 864*t) = 776 + 1296*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (776 + 1296*t) = 388 + 648*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (388 + 648*t) = 194 + 324*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (194 + 324*t) = 97 + 162*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (97 + 162*t) = 146 + 243*t) (rfl))))))

theorem ray_7_76 (t : ℕ) : Reduces (230 + 384*t) (86 + 144*t) := by
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · exact meet (ray_7_76_L t) (ray_7_76_W t)
  · rw [show 6*(86 + 144*t)+1 = 517 + 864*t by omega,
      show 6*(230 + 384*t)+1 = 1381 + 2304*t by omega]
    exact meet (ray_7_76_Q t) (ray_7_76_R t)

private theorem ray_7_103_L (t : ℕ) :
    collatzStep^[5] (311 + 384*t) = 263 + 324*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (311 + 384*t) = 467 + 576*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (467 + 576*t) = 701 + 864*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (701 + 864*t) = 1052 + 1296*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1052 + 1296*t) = 526 + 648*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (526 + 648*t) = 263 + 324*t) (rfl))))))

private theorem ray_7_103_W (t : ℕ) :
    collatzStep^[4] (155 + 192*t) = 263 + 324*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (155 + 192*t) = 233 + 288*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (233 + 288*t) = 350 + 432*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (350 + 432*t) = 175 + 216*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (175 + 216*t) = 263 + 324*t) (rfl)))))

private theorem ray_7_103_R (t : ℕ) :
    collatzStep^[8] (1867 + 2304*t) = 197 + 243*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1867 + 2304*t) = 2801 + 3456*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2801 + 3456*t) = 4202 + 5184*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (4202 + 5184*t) = 2101 + 2592*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2101 + 2592*t) = 3152 + 3888*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (3152 + 3888*t) = 1576 + 1944*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1576 + 1944*t) = 788 + 972*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (788 + 972*t) = 394 + 486*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (394 + 486*t) = 197 + 243*t) (rfl)))))))))

private theorem ray_7_103_Q (t : ℕ) :
    collatzStep^[7] (931 + 1152*t) = 197 + 243*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (931 + 1152*t) = 1397 + 1728*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1397 + 1728*t) = 2096 + 2592*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2096 + 2592*t) = 1048 + 1296*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1048 + 1296*t) = 524 + 648*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (524 + 648*t) = 262 + 324*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (262 + 324*t) = 131 + 162*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (131 + 162*t) = 197 + 243*t) (rfl))))))))

theorem ray_7_103 (t : ℕ) : Reduces (311 + 384*t) (155 + 192*t) := by
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · exact meet (ray_7_103_L t) (ray_7_103_W t)
  · rw [show 6*(155 + 192*t)+1 = 931 + 1152*t by omega,
      show 6*(311 + 384*t)+1 = 1867 + 2304*t by omega]
    exact meet (ray_7_103_Q t) (ray_7_103_R t)

private theorem ray_7_107_L (t : ℕ) :
    collatzStep^[4] (323 + 384*t) = 182 + 216*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (323 + 384*t) = 485 + 576*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (485 + 576*t) = 728 + 864*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (728 + 864*t) = 364 + 432*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (364 + 432*t) = 182 + 216*t) (rfl)))))

private theorem ray_7_107_W (t : ℕ) :
    collatzStep^[2] (242 + 288*t) = 182 + 216*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (242 + 288*t) = 121 + 144*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (121 + 144*t) = 182 + 216*t) (rfl)))

private theorem ray_7_107_R (t : ℕ) :
    collatzStep^[8] (1939 + 2304*t) = 614 + 729*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1939 + 2304*t) = 2909 + 3456*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2909 + 3456*t) = 4364 + 5184*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (4364 + 5184*t) = 2182 + 2592*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2182 + 2592*t) = 1091 + 1296*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1091 + 1296*t) = 1637 + 1944*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1637 + 1944*t) = 2456 + 2916*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2456 + 2916*t) = 1228 + 1458*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1228 + 1458*t) = 614 + 729*t) (rfl)))))))))

private theorem ray_7_107_Q (t : ℕ) :
    collatzStep^[6] (1453 + 1728*t) = 614 + 729*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1453 + 1728*t) = 2180 + 2592*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2180 + 2592*t) = 1090 + 1296*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1090 + 1296*t) = 545 + 648*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (545 + 648*t) = 818 + 972*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (818 + 972*t) = 409 + 486*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (409 + 486*t) = 614 + 729*t) (rfl)))))))

theorem ray_7_107 (t : ℕ) : Reduces (323 + 384*t) (242 + 288*t) := by
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · exact meet (ray_7_107_L t) (ray_7_107_W t)
  · rw [show 6*(242 + 288*t)+1 = 1453 + 1728*t by omega,
      show 6*(323 + 384*t)+1 = 1939 + 2304*t by omega]
    exact meet (ray_7_107_Q t) (ray_7_107_R t)

private theorem ray_7_109_L (t : ℕ) :
    collatzStep^[7] (329 + 384*t) = 209 + 243*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (329 + 384*t) = 494 + 576*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (494 + 576*t) = 247 + 288*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (247 + 288*t) = 371 + 432*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (371 + 432*t) = 557 + 648*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (557 + 648*t) = 836 + 972*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (836 + 972*t) = 418 + 486*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (418 + 486*t) = 209 + 243*t) (rfl))))))))

private theorem ray_7_109_W (t : ℕ) :
    collatzStep^[3] (185 + 216*t) = 209 + 243*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (185 + 216*t) = 278 + 324*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (278 + 324*t) = 139 + 162*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (139 + 162*t) = 209 + 243*t) (rfl))))

private theorem ray_7_109_R (t : ℕ) :
    collatzStep^[5] (1975 + 2304*t) = 1667 + 1944*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1975 + 2304*t) = 2963 + 3456*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2963 + 3456*t) = 4445 + 5184*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (4445 + 5184*t) = 6668 + 7776*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (6668 + 7776*t) = 3334 + 3888*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (3334 + 3888*t) = 1667 + 1944*t) (rfl))))))

private theorem ray_7_109_Q (t : ℕ) :
    collatzStep^[1] (1111 + 1296*t) = 1667 + 1944*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1111 + 1296*t) = 1667 + 1944*t) (rfl))

theorem ray_7_109 (t : ℕ) : Reduces (329 + 384*t) (185 + 216*t) := by
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · exact meet (ray_7_109_L t) (ray_7_109_W t)
  · rw [show 6*(185 + 216*t)+1 = 1111 + 1296*t by omega,
      show 6*(329 + 384*t)+1 = 1975 + 2304*t by omega]
    exact meet (ray_7_109_Q t) (ray_7_109_R t)

private theorem ray_8_11_L (t : ℕ) :
    collatzStep^[4] (35 + 768*t) = 20 + 432*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (35 + 768*t) = 53 + 1152*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (53 + 1152*t) = 80 + 1728*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (80 + 1728*t) = 40 + 864*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (40 + 864*t) = 20 + 432*t) (rfl)))))

private theorem ray_8_11_W (t : ℕ) :
    collatzStep^[2] (26 + 576*t) = 20 + 432*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (26 + 576*t) = 13 + 288*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (13 + 288*t) = 20 + 432*t) (rfl)))

private theorem ray_8_11_R (t : ℕ) :
    collatzStep^[9] (211 + 4608*t) = 101 + 2187*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (211 + 4608*t) = 317 + 6912*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (317 + 6912*t) = 476 + 10368*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (476 + 10368*t) = 238 + 5184*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (238 + 5184*t) = 119 + 2592*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (119 + 2592*t) = 179 + 3888*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (179 + 3888*t) = 269 + 5832*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (269 + 5832*t) = 404 + 8748*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (404 + 8748*t) = 202 + 4374*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (202 + 4374*t) = 101 + 2187*t) (rfl))))))))))

private theorem ray_8_11_Q (t : ℕ) :
    collatzStep^[7] (157 + 3456*t) = 101 + 2187*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (157 + 3456*t) = 236 + 5184*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (236 + 5184*t) = 118 + 2592*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (118 + 2592*t) = 59 + 1296*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (59 + 1296*t) = 89 + 1944*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (89 + 1944*t) = 134 + 2916*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (134 + 2916*t) = 67 + 1458*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (67 + 1458*t) = 101 + 2187*t) (rfl))))))))

theorem ray_8_11 (t : ℕ) : Reduces (35 + 768*t) (26 + 576*t) := by
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · exact meet (ray_8_11_L t) (ray_8_11_W t)
  · rw [show 6*(26 + 576*t)+1 = 157 + 3456*t by omega,
      show 6*(35 + 768*t)+1 = 211 + 4608*t by omega]
    exact meet (ray_8_11_Q t) (ray_8_11_R t)

private theorem ray_8_44_L (t : ℕ) :
    collatzStep^[5] (134 + 768*t) = 38 + 216*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (134 + 768*t) = 67 + 384*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (67 + 384*t) = 101 + 576*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (101 + 576*t) = 152 + 864*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (152 + 864*t) = 76 + 432*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (76 + 432*t) = 38 + 216*t) (rfl))))))

private theorem ray_8_44_W (t : ℕ) :
    collatzStep^[2] (50 + 288*t) = 38 + 216*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (50 + 288*t) = 25 + 144*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (25 + 144*t) = 38 + 216*t) (rfl)))

private theorem ray_8_44_R (t : ℕ) :
    collatzStep^[9] (805 + 4608*t) = 128 + 729*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (805 + 4608*t) = 1208 + 6912*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1208 + 6912*t) = 604 + 3456*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (604 + 3456*t) = 302 + 1728*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (302 + 1728*t) = 151 + 864*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (151 + 864*t) = 227 + 1296*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (227 + 1296*t) = 341 + 1944*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (341 + 1944*t) = 512 + 2916*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (512 + 2916*t) = 256 + 1458*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (256 + 1458*t) = 128 + 729*t) (rfl))))))))))

private theorem ray_8_44_Q (t : ℕ) :
    collatzStep^[6] (301 + 1728*t) = 128 + 729*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (301 + 1728*t) = 452 + 2592*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (452 + 2592*t) = 226 + 1296*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (226 + 1296*t) = 113 + 648*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (113 + 648*t) = 170 + 972*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (170 + 972*t) = 85 + 486*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (85 + 486*t) = 128 + 729*t) (rfl)))))))

theorem ray_8_44 (t : ℕ) : Reduces (134 + 768*t) (50 + 288*t) := by
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · exact meet (ray_8_44_L t) (ray_8_44_W t)
  · rw [show 6*(50 + 288*t)+1 = 301 + 1728*t by omega,
      show 6*(134 + 768*t)+1 = 805 + 4608*t by omega]
    exact meet (ray_8_44_Q t) (ray_8_44_R t)

private theorem ray_8_48_L (t : ℕ) :
    collatzStep^[8] (146 + 768*t) = 47 + 243*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (146 + 768*t) = 73 + 384*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (73 + 384*t) = 110 + 576*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (110 + 576*t) = 55 + 288*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (55 + 288*t) = 83 + 432*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (83 + 432*t) = 125 + 648*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (125 + 648*t) = 188 + 972*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (188 + 972*t) = 94 + 486*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (94 + 486*t) = 47 + 243*t) (rfl)))))))))

private theorem ray_8_48_W (t : ℕ) :
    collatzStep^[3] (41 + 216*t) = 47 + 243*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (41 + 216*t) = 62 + 324*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (62 + 324*t) = 31 + 162*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (31 + 162*t) = 47 + 243*t) (rfl))))

private theorem ray_8_48_R (t : ℕ) :
    collatzStep^[5] (877 + 4608*t) = 247 + 1296*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (877 + 4608*t) = 1316 + 6912*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1316 + 6912*t) = 658 + 3456*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (658 + 3456*t) = 329 + 1728*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (329 + 1728*t) = 494 + 2592*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (494 + 2592*t) = 247 + 1296*t) (rfl))))))

private theorem ray_8_48_Q (t : ℕ) :
    collatzStep^[0] (247 + 1296*t) = 247 + 1296*t :=
  (rfl)

theorem ray_8_48 (t : ℕ) : Reduces (146 + 768*t) (41 + 216*t) := by
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · exact meet (ray_8_48_L t) (ray_8_48_W t)
  · rw [show 6*(41 + 216*t)+1 = 247 + 1296*t by omega,
      show 6*(146 + 768*t)+1 = 877 + 4608*t by omega]
    exact meet (ray_8_48_Q t) (ray_8_48_R t)

private theorem ray_8_64_L (t : ℕ) :
    collatzStep^[4] (194 + 768*t) = 110 + 432*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (194 + 768*t) = 97 + 384*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (97 + 384*t) = 146 + 576*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (146 + 576*t) = 73 + 288*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (73 + 288*t) = 110 + 432*t) (rfl)))))

private theorem ray_8_64_W (t : ℕ) :
    collatzStep^[0] (110 + 432*t) = 110 + 432*t :=
  (rfl)

private theorem ray_8_64_R (t : ℕ) :
    collatzStep^[9] (1165 + 4608*t) = 62 + 243*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1165 + 4608*t) = 1748 + 6912*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1748 + 6912*t) = 874 + 3456*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (874 + 3456*t) = 437 + 1728*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (437 + 1728*t) = 656 + 2592*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (656 + 2592*t) = 328 + 1296*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (328 + 1296*t) = 164 + 648*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (164 + 648*t) = 82 + 324*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (82 + 324*t) = 41 + 162*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (41 + 162*t) = 62 + 243*t) (rfl))))))))))

private theorem ray_8_64_Q (t : ℕ) :
    collatzStep^[5] (661 + 2592*t) = 62 + 243*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (661 + 2592*t) = 992 + 3888*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (992 + 3888*t) = 496 + 1944*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (496 + 1944*t) = 248 + 972*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (248 + 972*t) = 124 + 486*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (124 + 486*t) = 62 + 243*t) (rfl))))))

theorem ray_8_64 (t : ℕ) : Reduces (194 + 768*t) (110 + 432*t) := by
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · exact meet (ray_8_64_L t) (ray_8_64_W t)
  · rw [show 6*(110 + 432*t)+1 = 661 + 2592*t by omega,
      show 6*(194 + 768*t)+1 = 1165 + 4608*t by omega]
    exact meet (ray_8_64_Q t) (ray_8_64_R t)

private theorem ray_8_128_L (t : ℕ) :
    collatzStep^[2] (386 + 768*t) = 290 + 576*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (386 + 768*t) = 193 + 384*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (193 + 384*t) = 290 + 576*t) (rfl)))

private theorem ray_8_128_W (t : ℕ) :
    collatzStep^[0] (290 + 576*t) = 290 + 576*t :=
  (rfl)

private theorem ray_8_128_R (t : ℕ) :
    collatzStep^[8] (2317 + 4608*t) = 245 + 486*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2317 + 4608*t) = 3476 + 6912*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (3476 + 6912*t) = 1738 + 3456*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1738 + 3456*t) = 869 + 1728*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (869 + 1728*t) = 1304 + 2592*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1304 + 2592*t) = 652 + 1296*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (652 + 1296*t) = 326 + 648*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (326 + 648*t) = 163 + 324*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (163 + 324*t) = 245 + 486*t) (rfl)))))))))

private theorem ray_8_128_Q (t : ℕ) :
    collatzStep^[6] (1741 + 3456*t) = 245 + 486*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1741 + 3456*t) = 2612 + 5184*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2612 + 5184*t) = 1306 + 2592*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1306 + 2592*t) = 653 + 1296*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (653 + 1296*t) = 980 + 1944*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (980 + 1944*t) = 490 + 972*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (490 + 972*t) = 245 + 486*t) (rfl)))))))

theorem ray_8_128 (t : ℕ) : Reduces (386 + 768*t) (290 + 576*t) := by
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · exact meet (ray_8_128_L t) (ray_8_128_W t)
  · rw [show 6*(290 + 576*t)+1 = 1741 + 3456*t by omega,
      show 6*(386 + 768*t)+1 = 2317 + 4608*t by omega]
    exact meet (ray_8_128_Q t) (ray_8_128_R t)

private theorem ray_8_162_L (t : ℕ) :
    collatzStep^[2] (488 + 768*t) = 122 + 192*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (488 + 768*t) = 244 + 384*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (244 + 384*t) = 122 + 192*t) (rfl)))

private theorem ray_8_162_W (t : ℕ) :
    collatzStep^[0] (122 + 192*t) = 122 + 192*t :=
  (rfl)

private theorem ray_8_162_R (t : ℕ) :
    collatzStep^[9] (2929 + 4608*t) = 155 + 243*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2929 + 4608*t) = 4394 + 6912*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (4394 + 6912*t) = 2197 + 3456*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2197 + 3456*t) = 3296 + 5184*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (3296 + 5184*t) = 1648 + 2592*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1648 + 2592*t) = 824 + 1296*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (824 + 1296*t) = 412 + 648*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (412 + 648*t) = 206 + 324*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (206 + 324*t) = 103 + 162*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (103 + 162*t) = 155 + 243*t) (rfl))))))))))

private theorem ray_8_162_Q (t : ℕ) :
    collatzStep^[7] (733 + 1152*t) = 155 + 243*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (733 + 1152*t) = 1100 + 1728*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1100 + 1728*t) = 550 + 864*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (550 + 864*t) = 275 + 432*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (275 + 432*t) = 413 + 648*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (413 + 648*t) = 620 + 972*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (620 + 972*t) = 310 + 486*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (310 + 486*t) = 155 + 243*t) (rfl))))))))

theorem ray_8_162 (t : ℕ) : Reduces (488 + 768*t) (122 + 192*t) := by
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · exact meet (ray_8_162_L t) (ray_8_162_W t)
  · rw [show 6*(122 + 192*t)+1 = 733 + 1152*t by omega,
      show 6*(488 + 768*t)+1 = 2929 + 4608*t by omega]
    exact meet (ray_8_162_Q t) (ray_8_162_R t)

private theorem ray_8_199_L (t : ℕ) :
    collatzStep^[5] (599 + 768*t) = 506 + 648*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (599 + 768*t) = 899 + 1152*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (899 + 1152*t) = 1349 + 1728*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1349 + 1728*t) = 2024 + 2592*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2024 + 2592*t) = 1012 + 1296*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1012 + 1296*t) = 506 + 648*t) (rfl))))))

private theorem ray_8_199_W (t : ℕ) :
    collatzStep^[4] (299 + 384*t) = 506 + 648*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (299 + 384*t) = 449 + 576*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (449 + 576*t) = 674 + 864*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (674 + 864*t) = 337 + 432*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (337 + 432*t) = 506 + 648*t) (rfl)))))

private theorem ray_8_199_R (t : ℕ) :
    collatzStep^[9] (3595 + 4608*t) = 569 + 729*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (3595 + 4608*t) = 5393 + 6912*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (5393 + 6912*t) = 8090 + 10368*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (8090 + 10368*t) = 4045 + 5184*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (4045 + 5184*t) = 6068 + 7776*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (6068 + 7776*t) = 3034 + 3888*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (3034 + 3888*t) = 1517 + 1944*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1517 + 1944*t) = 2276 + 2916*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2276 + 2916*t) = 1138 + 1458*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1138 + 1458*t) = 569 + 729*t) (rfl))))))))))

private theorem ray_8_199_Q (t : ℕ) :
    collatzStep^[8] (1795 + 2304*t) = 569 + 729*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1795 + 2304*t) = 2693 + 3456*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2693 + 3456*t) = 4040 + 5184*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (4040 + 5184*t) = 2020 + 2592*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2020 + 2592*t) = 1010 + 1296*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1010 + 1296*t) = 505 + 648*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (505 + 648*t) = 758 + 972*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (758 + 972*t) = 379 + 486*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (379 + 486*t) = 569 + 729*t) (rfl)))))))))

theorem ray_8_199 (t : ℕ) : Reduces (599 + 768*t) (299 + 384*t) := by
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · exact meet (ray_8_199_L t) (ray_8_199_W t)
  · rw [show 6*(299 + 384*t)+1 = 1795 + 2304*t by omega,
      show 6*(599 + 768*t)+1 = 3595 + 4608*t by omega]
    exact meet (ray_8_199_Q t) (ray_8_199_R t)

private theorem ray_8_205_L (t : ℕ) :
    collatzStep^[8] (617 + 768*t) = 587 + 729*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (617 + 768*t) = 926 + 1152*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (926 + 1152*t) = 463 + 576*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (463 + 576*t) = 695 + 864*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (695 + 864*t) = 1043 + 1296*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1043 + 1296*t) = 1565 + 1944*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1565 + 1944*t) = 2348 + 2916*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2348 + 2916*t) = 1174 + 1458*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1174 + 1458*t) = 587 + 729*t) (rfl)))))))))

private theorem ray_8_205_W (t : ℕ) :
    collatzStep^[4] (347 + 432*t) = 587 + 729*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (347 + 432*t) = 521 + 648*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (521 + 648*t) = 782 + 972*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (782 + 972*t) = 391 + 486*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (391 + 486*t) = 587 + 729*t) (rfl)))))

private theorem ray_8_205_R (t : ℕ) :
    collatzStep^[5] (3703 + 4608*t) = 3125 + 3888*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (3703 + 4608*t) = 5555 + 6912*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (5555 + 6912*t) = 8333 + 10368*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (8333 + 10368*t) = 12500 + 15552*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (12500 + 15552*t) = 6250 + 7776*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (6250 + 7776*t) = 3125 + 3888*t) (rfl))))))

private theorem ray_8_205_Q (t : ℕ) :
    collatzStep^[1] (2083 + 2592*t) = 3125 + 3888*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2083 + 2592*t) = 3125 + 3888*t) (rfl))

theorem ray_8_205 (t : ℕ) : Reduces (617 + 768*t) (347 + 432*t) := by
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · exact meet (ray_8_205_L t) (ray_8_205_W t)
  · rw [show 6*(347 + 432*t)+1 = 2083 + 2592*t by omega,
      show 6*(617 + 768*t)+1 = 3703 + 4608*t by omega]
    exact meet (ray_8_205_Q t) (ray_8_205_R t)

private theorem ray_8_219_L (t : ℕ) :
    collatzStep^[8] (659 + 768*t) = 209 + 243*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (659 + 768*t) = 989 + 1152*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (989 + 1152*t) = 1484 + 1728*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1484 + 1728*t) = 742 + 864*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (742 + 864*t) = 371 + 432*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (371 + 432*t) = 557 + 648*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (557 + 648*t) = 836 + 972*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (836 + 972*t) = 418 + 486*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (418 + 486*t) = 209 + 243*t) (rfl)))))))))

private theorem ray_8_219_W (t : ℕ) :
    collatzStep^[2] (278 + 324*t) = 209 + 243*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (278 + 324*t) = 139 + 162*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (139 + 162*t) = 209 + 243*t) (rfl)))

private theorem ray_8_219_R (t : ℕ) :
    collatzStep^[6] (3955 + 4608*t) = 1669 + 1944*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (3955 + 4608*t) = 5933 + 6912*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (5933 + 6912*t) = 8900 + 10368*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (8900 + 10368*t) = 4450 + 5184*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (4450 + 5184*t) = 2225 + 2592*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2225 + 2592*t) = 3338 + 3888*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (3338 + 3888*t) = 1669 + 1944*t) (rfl)))))))

private theorem ray_8_219_Q (t : ℕ) :
    collatzStep^[0] (1669 + 1944*t) = 1669 + 1944*t :=
  (rfl)

theorem ray_8_219 (t : ℕ) : Reduces (659 + 768*t) (278 + 324*t) := by
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · exact meet (ray_8_219_L t) (ray_8_219_W t)
  · rw [show 6*(278 + 324*t)+1 = 1669 + 1944*t by omega,
      show 6*(659 + 768*t)+1 = 3955 + 4608*t by omega]
    exact meet (ray_8_219_Q t) (ray_8_219_R t)

private theorem ray_8_224_L (t : ℕ) :
    collatzStep^[2] (674 + 768*t) = 506 + 576*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (674 + 768*t) = 337 + 384*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (337 + 384*t) = 506 + 576*t) (rfl)))

private theorem ray_8_224_W (t : ℕ) :
    collatzStep^[0] (506 + 576*t) = 506 + 576*t :=
  (rfl)

private theorem ray_8_224_R (t : ℕ) :
    collatzStep^[9] (4045 + 4608*t) = 641 + 729*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (4045 + 4608*t) = 6068 + 6912*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (6068 + 6912*t) = 3034 + 3456*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (3034 + 3456*t) = 1517 + 1728*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1517 + 1728*t) = 2276 + 2592*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2276 + 2592*t) = 1138 + 1296*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1138 + 1296*t) = 569 + 648*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (569 + 648*t) = 854 + 972*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (854 + 972*t) = 427 + 486*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (427 + 486*t) = 641 + 729*t) (rfl))))))))))

private theorem ray_8_224_Q (t : ℕ) :
    collatzStep^[7] (3037 + 3456*t) = 641 + 729*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (3037 + 3456*t) = 4556 + 5184*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (4556 + 5184*t) = 2278 + 2592*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2278 + 2592*t) = 1139 + 1296*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1139 + 1296*t) = 1709 + 1944*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1709 + 1944*t) = 2564 + 2916*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2564 + 2916*t) = 1282 + 1458*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1282 + 1458*t) = 641 + 729*t) (rfl))))))))

theorem ray_8_224 (t : ℕ) : Reduces (674 + 768*t) (506 + 576*t) := by
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · exact meet (ray_8_224_L t) (ray_8_224_W t)
  · rw [show 6*(506 + 576*t)+1 = 3037 + 3456*t by omega,
      show 6*(674 + 768*t)+1 = 4045 + 4608*t by omega]
    exact meet (ray_8_224_Q t) (ray_8_224_R t)

private theorem ray_8_232_L (t : ℕ) :
    collatzStep^[8] (698 + 768*t) = 74 + 81*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (698 + 768*t) = 349 + 384*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (349 + 384*t) = 524 + 576*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (524 + 576*t) = 262 + 288*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (262 + 288*t) = 131 + 144*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (131 + 144*t) = 197 + 216*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (197 + 216*t) = 296 + 324*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (296 + 324*t) = 148 + 162*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (148 + 162*t) = 74 + 81*t) (rfl)))))))))

private theorem ray_8_232_W (t : ℕ) :
    collatzStep^[2] (98 + 108*t) = 74 + 81*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (98 + 108*t) = 49 + 54*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (49 + 54*t) = 74 + 81*t) (rfl)))

private theorem ray_8_232_R (t : ℕ) :
    collatzStep^[7] (4189 + 4608*t) = 884 + 972*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (4189 + 4608*t) = 6284 + 6912*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (6284 + 6912*t) = 3142 + 3456*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (3142 + 3456*t) = 1571 + 1728*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1571 + 1728*t) = 2357 + 2592*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2357 + 2592*t) = 3536 + 3888*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (3536 + 3888*t) = 1768 + 1944*t) (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1768 + 1944*t) = 884 + 972*t) (rfl))))))))

private theorem ray_8_232_Q (t : ℕ) :
    collatzStep^[1] (589 + 648*t) = 884 + 972*t :=
  (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (589 + 648*t) = 884 + 972*t) (rfl))

theorem ray_8_232 (t : ℕ) : Reduces (698 + 768*t) (98 + 108*t) := by
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · exact meet (ray_8_232_L t) (ray_8_232_W t)
  · rw [show 6*(98 + 108*t)+1 = 589 + 648*t by omega,
      show 6*(698 + 768*t)+1 = 4189 + 4608*t by omega]
    exact meet (ray_8_232_Q t) (ray_8_232_R t)

/-- The atlas domain. Each constructor is a full arithmetic progression,
not a finite sample. -/
inductive Covered : ℕ → Prop where
  | ray_6_29 (t : ℕ) : Covered (89 + 192*t)
  | ray_6_59 (t : ℕ) : Covered (179 + 192*t)
  | ray_7_16 (t : ℕ) : Covered (50 + 384*t)
  | ray_7_76 (t : ℕ) : Covered (230 + 384*t)
  | ray_7_103 (t : ℕ) : Covered (311 + 384*t)
  | ray_7_107 (t : ℕ) : Covered (323 + 384*t)
  | ray_7_109 (t : ℕ) : Covered (329 + 384*t)
  | ray_8_11 (t : ℕ) : Covered (35 + 768*t)
  | ray_8_44 (t : ℕ) : Covered (134 + 768*t)
  | ray_8_48 (t : ℕ) : Covered (146 + 768*t)
  | ray_8_64 (t : ℕ) : Covered (194 + 768*t)
  | ray_8_128 (t : ℕ) : Covered (386 + 768*t)
  | ray_8_162 (t : ℕ) : Covered (488 + 768*t)
  | ray_8_199 (t : ℕ) : Covered (599 + 768*t)
  | ray_8_205 (t : ℕ) : Covered (617 + 768*t)
  | ray_8_219 (t : ℕ) : Covered (659 + 768*t)
  | ray_8_224 (t : ℕ) : Covered (674 + 768*t)
  | ray_8_232 (t : ℕ) : Covered (698 + 768*t)

theorem covered_reduces {z : ℕ} (h : Covered z) :
    ∃ w, Reduces z w := by
  cases h with
  | ray_6_29 t => exact ⟨50 + 108*t, ray_6_29 t⟩
  | ray_6_59 t => exact ⟨134 + 144*t, ray_6_59 t⟩
  | ray_7_16 t => exact ⟨14 + 108*t, ray_7_16 t⟩
  | ray_7_76 t => exact ⟨86 + 144*t, ray_7_76 t⟩
  | ray_7_103 t => exact ⟨155 + 192*t, ray_7_103 t⟩
  | ray_7_107 t => exact ⟨242 + 288*t, ray_7_107 t⟩
  | ray_7_109 t => exact ⟨185 + 216*t, ray_7_109 t⟩
  | ray_8_11 t => exact ⟨26 + 576*t, ray_8_11 t⟩
  | ray_8_44 t => exact ⟨50 + 288*t, ray_8_44 t⟩
  | ray_8_48 t => exact ⟨41 + 216*t, ray_8_48 t⟩
  | ray_8_64 t => exact ⟨110 + 432*t, ray_8_64 t⟩
  | ray_8_128 t => exact ⟨290 + 576*t, ray_8_128 t⟩
  | ray_8_162 t => exact ⟨122 + 192*t, ray_8_162 t⟩
  | ray_8_199 t => exact ⟨299 + 384*t, ray_8_199 t⟩
  | ray_8_205 t => exact ⟨347 + 432*t, ray_8_205 t⟩
  | ray_8_219 t => exact ⟨278 + 324*t, ray_8_219 t⟩
  | ray_8_224 t => exact ⟨506 + 576*t, ray_8_224 t⟩
  | ray_8_232 t => exact ⟨98 + 108*t, ray_8_232 t⟩

/-- The remaining parent domain, retaining the original PP-0008 progression. -/
def Residual (z : ℕ) : Prop := z % 3 = 2 ∧ ¬ Covered z

/-- All gate implications follow from the residual implications by
well-founded induction on the original parent z. No new gate rank is
silently substituted, and no fixed clock is required on the residual. -/
theorem gates_of_residual {P : ℕ → Prop} (hp : DefectBridge.Invariant P)
    (h : ∀ z, Residual z → DefectBridge.Bridge P z) :
    ∀ z, z % 3 = 2 → DefectBridge.Bridge P z := by
  intro z
  induction z using Nat.strong_induction_on with
  | _ z ih =>
    intro hz
    classical
    by_cases hc : Covered z
    · obtain ⟨w,hw⟩ := covered_reduces hc
      exact (transport hp hw).mpr (ih w hw.2.1 hw.2.2.1)
    · exact h z ⟨hz,hc⟩

theorem collatz_iff_residual :
    collatzConjecture ↔ ∀ z, Residual z → DefectBridge.Bridge reachesOne z := by
  constructor
  · intro hc z _ _
    exact hc _ (by omega)
  · intro h
    exact DefectBridge.collatz_iff_one_sided_bridge.mpr
      (gates_of_residual DefectBridge.reachesOne_invariant h)

/-- Exact classification of the parameter-index residues covered by the
atlas, as a list of residues modulo 256. -/
def coveredResidues : List ℕ := [11, 16, 29, 44, 48, 59, 64, 76, 93, 103, 107, 109, 123, 128, 144, 157, 162, 187, 199, 204, 205, 219, 221, 224, 231, 232, 235, 237, 251]

theorem covered_count : coveredResidues.length = 29 := by decide

theorem covered_residues_distinct : coveredResidues.Nodup := by decide

/-- The exact arithmetic classification before reduction modulo 256. -/
def RayResidue (k : ℕ) : Prop :=
    k % 64 = 29 ∨
    k % 64 = 59 ∨
    k % 128 = 16 ∨
    k % 128 = 76 ∨
    k % 128 = 103 ∨
    k % 128 = 107 ∨
    k % 128 = 109 ∨
    k % 256 = 11 ∨
    k % 256 = 44 ∨
    k % 256 = 48 ∨
    k % 256 = 64 ∨
    k % 256 = 128 ∨
    k % 256 = 162 ∨
    k % 256 = 199 ∨
    k % 256 = 205 ∨
    k % 256 = 219 ∨
    k % 256 = 224 ∨
    k % 256 = 232

private theorem covered_index_aux {z : ℕ} (h : Covered z) :
    ∀ k : ℕ, z = 2+3*k → RayResidue k := by
  unfold RayResidue
  cases h with
    | ray_6_29 t => intro k he; exact Or.inl (by omega)
    | ray_6_59 t => intro k he; exact Or.inr (Or.inl (by omega))
    | ray_7_16 t => intro k he; exact Or.inr (Or.inr (Or.inl (by omega)))
    | ray_7_76 t => intro k he; exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    | ray_7_103 t => intro k he; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    | ray_7_107 t => intro k he; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    | ray_7_109 t => intro k he; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
    | ray_8_11 t => intro k he; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
    | ray_8_44 t => intro k he; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
    | ray_8_48 t => intro k he; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
    | ray_8_64 t => intro k he; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
    | ray_8_128 t => intro k he; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
    | ray_8_162 t => intro k he; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
    | ray_8_199 t => intro k he; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))
    | ray_8_205 t => intro k he; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))
    | ray_8_219 t => intro k he; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))
    | ray_8_224 t => intro k he; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))
    | ray_8_232 t => intro k he; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))))))))))

theorem covered_iff_ray_residue (k : ℕ) :
    Covered (2+3*k) ↔ RayResidue k := by
  constructor
  · intro h
    exact covered_index_aux h k rfl
  · unfold RayResidue
    intro h
    rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17
    · have he : 2+3*k = 89+192*(k/64) := by omega
      rw [he]
      exact Covered.ray_6_29 _
    · have he : 2+3*k = 179+192*(k/64) := by omega
      rw [he]
      exact Covered.ray_6_59 _
    · have he : 2+3*k = 50+384*(k/128) := by omega
      rw [he]
      exact Covered.ray_7_16 _
    · have he : 2+3*k = 230+384*(k/128) := by omega
      rw [he]
      exact Covered.ray_7_76 _
    · have he : 2+3*k = 311+384*(k/128) := by omega
      rw [he]
      exact Covered.ray_7_103 _
    · have he : 2+3*k = 323+384*(k/128) := by omega
      rw [he]
      exact Covered.ray_7_107 _
    · have he : 2+3*k = 329+384*(k/128) := by omega
      rw [he]
      exact Covered.ray_7_109 _
    · have he : 2+3*k = 35+768*(k/256) := by omega
      rw [he]
      exact Covered.ray_8_11 _
    · have he : 2+3*k = 134+768*(k/256) := by omega
      rw [he]
      exact Covered.ray_8_44 _
    · have he : 2+3*k = 146+768*(k/256) := by omega
      rw [he]
      exact Covered.ray_8_48 _
    · have he : 2+3*k = 194+768*(k/256) := by omega
      rw [he]
      exact Covered.ray_8_64 _
    · have he : 2+3*k = 386+768*(k/256) := by omega
      rw [he]
      exact Covered.ray_8_128 _
    · have he : 2+3*k = 488+768*(k/256) := by omega
      rw [he]
      exact Covered.ray_8_162 _
    · have he : 2+3*k = 599+768*(k/256) := by omega
      rw [he]
      exact Covered.ray_8_199 _
    · have he : 2+3*k = 617+768*(k/256) := by omega
      rw [he]
      exact Covered.ray_8_205 _
    · have he : 2+3*k = 659+768*(k/256) := by omega
      rw [he]
      exact Covered.ray_8_219 _
    · have he : 2+3*k = 674+768*(k/256) := by omega
      rw [he]
      exact Covered.ray_8_224 _
    · have he : 2+3*k = 698+768*(k/256) := by omega
      rw [he]
      exact Covered.ray_8_232 _

set_option maxHeartbeats 3000000 in
/-- A finite kernel check ties the eighteen ray constructors to the
twenty-nine listed index residues. -/
theorem covered_iff_index (k : ℕ) :
    Covered (2+3*k) ↔ k % 256 ∈ coveredResidues := by
  have h64 : (k % 256) % 64 = k % 64 :=
    Nat.mod_mod_of_dvd _ (by decide)
  have h128 : (k % 256) % 128 = k % 128 :=
    Nat.mod_mod_of_dvd _ (by decide)
  have hr : RayResidue (k % 256) ↔ RayResidue k := by
    simp only [RayResidue, h64, h128, Nat.mod_mod]
  have hfinite : ∀ r : ℕ, r < 256 → (RayResidue r ↔ r ∈ coveredResidues) := by
    intro r h
    unfold RayResidue coveredResidues
    interval_cases r <;> decide
  exact (covered_iff_ray_residue k).trans
    (hr.symm.trans (hfinite _ (Nat.mod_lt _ (by decide))))

end Collatz.ParentGateAtlas

#print axioms Collatz.ParentGateAtlas.transport
#print axioms Collatz.ParentGateAtlas.one_gate_path
#print axioms Collatz.ParentGateAtlas.ray_6_29
#print axioms Collatz.ParentGateAtlas.ray_6_59
#print axioms Collatz.ParentGateAtlas.ray_7_16
#print axioms Collatz.ParentGateAtlas.ray_7_76
#print axioms Collatz.ParentGateAtlas.ray_7_103
#print axioms Collatz.ParentGateAtlas.ray_7_107
#print axioms Collatz.ParentGateAtlas.ray_7_109
#print axioms Collatz.ParentGateAtlas.ray_8_11
#print axioms Collatz.ParentGateAtlas.ray_8_44
#print axioms Collatz.ParentGateAtlas.ray_8_48
#print axioms Collatz.ParentGateAtlas.ray_8_64
#print axioms Collatz.ParentGateAtlas.ray_8_128
#print axioms Collatz.ParentGateAtlas.ray_8_162
#print axioms Collatz.ParentGateAtlas.ray_8_199
#print axioms Collatz.ParentGateAtlas.ray_8_205
#print axioms Collatz.ParentGateAtlas.ray_8_219
#print axioms Collatz.ParentGateAtlas.ray_8_224
#print axioms Collatz.ParentGateAtlas.ray_8_232
#print axioms Collatz.ParentGateAtlas.covered_reduces
#print axioms Collatz.ParentGateAtlas.gates_of_residual
#print axioms Collatz.ParentGateAtlas.collatz_iff_residual
#print axioms Collatz.ParentGateAtlas.covered_count
#print axioms Collatz.ParentGateAtlas.covered_residues_distinct
#print axioms Collatz.ParentGateAtlas.covered_iff_ray_residue
#print axioms Collatz.ParentGateAtlas.covered_iff_index
