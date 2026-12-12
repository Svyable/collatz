import Init
import Std.Tactic
namespace CollatzBridgeCensus
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3*n+1)/2
def ev (p : Nat × Nat) (x : Nat) := p.1*x+p.2
def astep (p : Nat × Nat) : Nat × Nat :=
  if p.2 % 2 = 0 then (p.1/2,p.2/2) else (3*(p.1/2),3*(p.2/2)+2)
def arun : Nat → Nat × Nat → Nat × Nat
  | 0,p => p
  | t+1,p => arun t (astep p)
def run : Nat → Nat → Nat
  | 0,n => n
  | t+1,n => run t (T n)
def ok : Nat → Nat × Nat → Bool
  | 0,_ => true
  | t+1,p => (p.1 % 2 == 0) && ok t (astep p)

theorem step_sound (p : Nat × Nat) (x : Nat) (h : p.1 % 2 = 0) :
    ev (astep p) x = T (ev p x) := by
  have hp : p.1 = 2*(p.1/2) := by omega
  have hx : p.1*x = 2*((p.1/2)*x) := calc
    p.1*x = (2*(p.1/2))*x := congrArg (· * x) hp
    _ = 2*((p.1/2)*x) := Nat.mul_assoc _ _ _
  by_cases hb : p.2 % 2 = 0
  · simp [astep, ev, T, hb, hx]
    omega
  · simp [astep, ev, T, hb, hx, Nat.mul_assoc]
    omega

theorem arun_sound (t : Nat) (p : Nat × Nat) (x : Nat) (h : ok t p = true) :
    ev (arun t p) x = run t (ev p x) := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    simp only [ok, Bool.and_eq_true, beq_iff_eq] at h
    change ev (arun t (astep p)) x = run t (T (ev p x))
    rw [ih (astep p) h.2, step_sound p x h.1]

def left (d r : Nat) : Nat × Nat := (144*2^d,10+144*r)
def right (d r : Nat) : Nat × Nat := (1296*2^d,89+1296*r)
def good (d r t : Nat) : Bool :=
  ok t (left d r) && ok t (right d r) && (arun t (left d r) == arun t (right d r))
theorem row (d r t : Nat) (h : good d r t = true) (x : Nat) :
    run t (ev (left d r) x) = run t (ev (right d r) x) := by
  simp only [good, Bool.and_eq_true, beq_iff_eq] at h
  calc
    _ = ev (arun t (left d r)) x := (arun_sound t (left d r) x h.1.1).symm
    _ = ev (arun t (right d r)) x := congrArg (fun p => ev p x) h.2
    _ = _ := arun_sound t (right d r) x h.1.2

theorem bridge_1 (x : Nat) : run 15 (ev (left 11 1239) x) = run 15 (ev (right 11 1239) x) := row 11 1239 15 (by decide) x
theorem bridge_2 (x : Nat) : run 16 (ev (left 12 2775) x) = run 16 (ev (right 12 2775) x) := row 12 2775 16 (by decide) x
theorem bridge_3 (x : Nat) : run 17 (ev (left 13 1076) x) = run 17 (ev (right 13 1076) x) := row 13 1076 17 (by decide) x
theorem bridge_4 (x : Nat) : run 17 (ev (left 13 3799) x) = run 17 (ev (right 13 3799) x) := row 13 3799 17 (by decide) x
theorem bridge_5 (x : Nat) : run 17 (ev (left 13 7639) x) = run 17 (ev (right 13 7639) x) := row 13 7639 17 (by decide) x
theorem bridge_6 (x : Nat) : run 18 (ev (left 14 14896) x) = run 18 (ev (right 14 14896) x) := row 14 14896 18 (by decide) x
theorem bridge_7 (x : Nat) : run 18 (ev (left 14 9016) x) = run 18 (ev (right 14 9016) x) := row 14 9016 18 (by decide) x
theorem bridge_8 (x : Nat) : run 18 (ev (left 14 3124) x) = run 18 (ev (right 14 3124) x) := row 14 3124 18 (by decide) x
theorem bridge_9 (x : Nat) : run 18 (ev (left 14 2740) x) = run 18 (ev (right 14 2740) x) := row 14 2740 18 (by decide) x
theorem bridge_10 (x : Nat) : run 18 (ev (left 14 13148) x) = run 18 (ev (right 14 13148) x) := row 14 13148 18 (by decide) x
theorem bridge_11 (x : Nat) : run 18 (ev (left 14 6695) x) = run 18 (ev (right 14 6695) x) := row 14 6695 18 (by decide) x
theorem bridge_12 (x : Nat) : run 18 (ev (left 14 13335) x) = run 18 (ev (right 14 13335) x) := row 14 13335 18 (by decide) x
theorem bridge_13 (x : Nat) : run 18 (ev (left 14 343) x) = run 18 (ev (right 14 343) x) := row 14 343 18 (by decide) x
theorem bridge_14 (x : Nat) : run 18 (ev (left 14 1751) x) = run 18 (ev (right 14 1751) x) := row 14 1751 18 (by decide) x
theorem bridge_15 (x : Nat) : run 18 (ev (left 14 1495) x) = run 18 (ev (right 14 1495) x) := row 14 1495 18 (by decide) x
theorem bridge_16 (x : Nat) : run 18 (ev (left 14 16247) x) = run 18 (ev (right 14 16247) x) := row 14 16247 18 (by decide) x
theorem bridge_17 (x : Nat) : run 18 (ev (left 14 14719) x) = run 18 (ev (right 14 14719) x) := row 14 14719 18 (by decide) x
theorem bridge_18 (x : Nat) : run 19 (ev (left 15 18992) x) = run 19 (ev (right 15 18992) x) := row 15 18992 19 (by decide) x
theorem bridge_19 (x : Nat) : run 19 (ev (left 15 9520) x) = run 19 (ev (right 15 9520) x) := row 15 9520 19 (by decide) x
theorem bridge_20 (x : Nat) : run 19 (ev (left 15 15728) x) = run 19 (ev (right 15 15728) x) := row 15 15728 19 (by decide) x
theorem bridge_21 (x : Nat) : run 19 (ev (left 15 28968) x) = run 19 (ev (right 15 28968) x) := row 15 28968 19 (by decide) x
theorem bridge_22 (x : Nat) : run 19 (ev (left 15 27240) x) = run 19 (ev (right 15 27240) x) := row 15 27240 19 (by decide) x
theorem bridge_23 (x : Nat) : run 19 (ev (left 15 25144) x) = run 19 (ev (right 15 25144) x) := row 15 25144 19 (by decide) x
theorem bridge_24 (x : Nat) : run 19 (ev (left 15 13112) x) = run 19 (ev (right 15 13112) x) := row 15 13112 19 (by decide) x
theorem bridge_25 (x : Nat) : run 19 (ev (left 15 3332) x) = run 19 (ev (right 15 3332) x) := row 15 3332 19 (by decide) x
theorem bridge_26 (x : Nat) : run 19 (ev (left 15 7252) x) = run 19 (ev (right 15 7252) x) := row 15 7252 19 (by decide) x
theorem bridge_27 (x : Nat) : run 19 (ev (left 15 15412) x) = run 19 (ev (right 15 15412) x) := row 15 15412 19 (by decide) x
theorem bridge_28 (x : Nat) : run 19 (ev (left 15 6964) x) = run 19 (ev (right 15 6964) x) := row 15 6964 19 (by decide) x
theorem bridge_29 (x : Nat) : run 19 (ev (left 15 15028) x) = run 19 (ev (right 15 15028) x) := row 15 15028 19 (by decide) x
theorem bridge_30 (x : Nat) : run 19 (ev (left 15 756) x) = run 19 (ev (right 15 756) x) := row 15 756 19 (by decide) x
theorem bridge_31 (x : Nat) : run 19 (ev (left 15 17244) x) = run 19 (ev (right 15 17244) x) := row 15 17244 19 (by decide) x
theorem bridge_32 (x : Nat) : run 19 (ev (left 15 21931) x) = run 19 (ev (right 15 21931) x) := row 15 21931 19 (by decide) x
theorem bridge_33 (x : Nat) : run 19 (ev (left 15 31771) x) = run 19 (ev (right 15 31771) x) := row 15 31771 19 (by decide) x
theorem bridge_34 (x : Nat) : run 19 (ev (left 15 24839) x) = run 19 (ev (right 15 24839) x) := row 15 24839 19 (by decide) x
theorem bridge_35 (x : Nat) : run 19 (ev (left 15 18983) x) = run 19 (ev (right 15 18983) x) := row 15 18983 19 (by decide) x
theorem bridge_36 (x : Nat) : run 19 (ev (left 15 4903) x) = run 19 (ev (right 15 4903) x) := row 15 4903 19 (by decide) x
theorem bridge_37 (x : Nat) : run 19 (ev (left 15 18343) x) = run 19 (ev (right 15 18343) x) := row 15 18343 19 (by decide) x
theorem bridge_38 (x : Nat) : run 19 (ev (left 15 9239) x) = run 19 (ev (right 15 9239) x) := row 15 9239 19 (by decide) x
theorem bridge_39 (x : Nat) : run 19 (ev (left 15 27927) x) = run 19 (ev (right 15 27927) x) := row 15 27927 19 (by decide) x
theorem bridge_40 (x : Nat) : run 19 (ev (left 15 8599) x) = run 19 (ev (right 15 8599) x) := row 15 8599 19 (by decide) x
theorem bridge_41 (x : Nat) : run 19 (ev (left 15 14935) x) = run 19 (ev (right 15 14935) x) := row 15 14935 19 (by decide) x
theorem bridge_42 (x : Nat) : run 19 (ev (left 15 29015) x) = run 19 (ev (right 15 29015) x) := row 15 29015 19 (by decide) x
theorem bridge_43 (x : Nat) : run 19 (ev (left 15 5847) x) = run 19 (ev (right 15 5847) x) := row 15 5847 19 (by decide) x
theorem bridge_44 (x : Nat) : run 19 (ev (left 15 2519) x) = run 19 (ev (right 15 2519) x) := row 15 2519 19 (by decide) x
theorem bridge_45 (x : Nat) : run 19 (ev (left 15 30167) x) = run 19 (ev (right 15 30167) x) := row 15 30167 19 (by decide) x
theorem bridge_46 (x : Nat) : run 19 (ev (left 15 1655) x) = run 19 (ev (right 15 1655) x) := row 15 1655 19 (by decide) x
theorem bridge_47 (x : Nat) : run 19 (ev (left 15 3959) x) = run 19 (ev (right 15 3959) x) := row 15 3959 19 (by decide) x
theorem bridge_48 (x : Nat) : run 19 (ev (left 15 6383) x) = run 19 (ev (right 15 6383) x) := row 15 6383 19 (by decide) x
theorem bridge_49 (x : Nat) : run 19 (ev (left 15 10367) x) = run 19 (ev (right 15 10367) x) := row 15 10367 19 (by decide) x
theorem bridge_50 (x : Nat) : run 19 (ev (left 15 10623) x) = run 19 (ev (right 15 10623) x) := row 15 10623 19 (by decide) x
theorem bridge_51 (x : Nat) : run 20 (ev (left 16 48448) x) = run 20 (ev (right 16 48448) x) := row 16 48448 20 (by decide) x
theorem bridge_52 (x : Nat) : run 20 (ev (left 16 52944) x) = run 20 (ev (right 16 52944) x) := row 16 52944 20 (by decide) x
theorem bridge_53 (x : Nat) : run 20 (ev (left 16 21040) x) = run 20 (ev (right 16 21040) x) := row 16 21040 20 (by decide) x
theorem bridge_54 (x : Nat) : run 20 (ev (left 16 10800) x) = run 20 (ev (right 16 10800) x) := row 16 10800 20 (by decide) x
theorem bridge_55 (x : Nat) : run 20 (ev (left 16 50480) x) = run 20 (ev (right 16 50480) x) := row 16 50480 20 (by decide) x
theorem bridge_56 (x : Nat) : run 20 (ev (left 16 45872) x) = run 20 (ev (right 16 45872) x) := row 16 45872 20 (by decide) x
theorem bridge_57 (x : Nat) : run 20 (ev (left 16 33456) x) = run 20 (ev (right 16 33456) x) := row 16 33456 20 (by decide) x
theorem bridge_58 (x : Nat) : run 20 (ev (left 16 23920) x) = run 20 (ev (right 16 23920) x) := row 16 23920 20 (by decide) x
theorem bridge_59 (x : Nat) : run 20 (ev (left 16 19312) x) = run 20 (ev (right 16 19312) x) := row 16 19312 20 (by decide) x
theorem bridge_60 (x : Nat) : run 20 (ev (left 16 4392) x) = run 20 (ev (right 16 4392) x) := row 16 4392 20 (by decide) x
theorem bridge_61 (x : Nat) : run 20 (ev (left 16 50984) x) = run 20 (ev (right 16 50984) x) := row 16 50984 20 (by decide) x
theorem bridge_62 (x : Nat) : run 20 (ev (left 16 2664) x) = run 20 (ev (right 16 2664) x) := row 16 2664 20 (by decide) x
theorem bridge_63 (x : Nat) : run 20 (ev (left 16 16952) x) = run 20 (ev (right 16 16952) x) := row 16 16952 20 (by decide) x
theorem bridge_64 (x : Nat) : run 20 (ev (left 16 16696) x) = run 20 (ev (right 16 16696) x) := row 16 16696 20 (by decide) x
theorem bridge_65 (x : Nat) : run 20 (ev (left 16 37688) x) = run 20 (ev (right 16 37688) x) := row 16 37688 20 (by decide) x
theorem bridge_66 (x : Nat) : run 20 (ev (left 16 64312) x) = run 20 (ev (right 16 64312) x) := row 16 64312 20 (by decide) x
theorem bridge_67 (x : Nat) : run 20 (ev (left 16 11524) x) = run 20 (ev (right 16 11524) x) := row 16 11524 20 (by decide) x
theorem bridge_68 (x : Nat) : run 20 (ev (left 16 6916) x) = run 20 (ev (right 16 6916) x) := row 16 6916 20 (by decide) x
theorem bridge_69 (x : Nat) : run 20 (ev (left 16 64596) x) = run 20 (ev (right 16 64596) x) := row 16 64596 20 (by decide) x
theorem bridge_70 (x : Nat) : run 20 (ev (left 16 36436) x) = run 20 (ev (right 16 36436) x) := row 16 36436 20 (by decide) x
theorem bridge_71 (x : Nat) : run 20 (ev (left 16 63316) x) = run 20 (ev (right 16 63316) x) := row 16 63316 20 (by decide) x
theorem bridge_72 (x : Nat) : run 20 (ev (left 16 30772) x) = run 20 (ev (right 16 30772) x) := row 16 30772 20 (by decide) x
theorem bridge_73 (x : Nat) : run 20 (ev (left 16 23604) x) = run 20 (ev (right 16 23604) x) := row 16 23604 20 (by decide) x
theorem bridge_74 (x : Nat) : run 20 (ev (left 16 30260) x) = run 20 (ev (right 16 30260) x) := row 16 30260 20 (by decide) x
theorem bridge_75 (x : Nat) : run 20 (ev (left 16 31540) x) = run 20 (ev (right 16 31540) x) := row 16 31540 20 (by decide) x
theorem bridge_76 (x : Nat) : run 20 (ev (left 16 17588) x) = run 20 (ev (right 16 17588) x) := row 16 17588 20 (by decide) x
theorem bridge_77 (x : Nat) : run 20 (ev (left 16 23220) x) = run 20 (ev (right 16 23220) x) := row 16 23220 20 (by decide) x
theorem bridge_78 (x : Nat) : run 20 (ev (left 16 55924) x) = run 20 (ev (right 16 55924) x) := row 16 55924 20 (by decide) x
theorem bridge_79 (x : Nat) : run 20 (ev (left 16 29940) x) = run 20 (ev (right 16 29940) x) := row 16 29940 20 (by decide) x
theorem bridge_80 (x : Nat) : run 20 (ev (left 16 58100) x) = run 20 (ev (right 16 58100) x) := row 16 58100 20 (by decide) x
theorem bridge_81 (x : Nat) : run 20 (ev (left 16 9052) x) = run 20 (ev (right 16 9052) x) := row 16 9052 20 (by decide) x
theorem bridge_82 (x : Nat) : run 20 (ev (left 16 19292) x) = run 20 (ev (right 16 19292) x) := row 16 19292 20 (by decide) x
theorem bridge_83 (x : Nat) : run 20 (ev (left 16 38518) x) = run 20 (ev (right 16 38518) x) := row 16 38518 20 (by decide) x
theorem bridge_84 (x : Nat) : run 20 (ev (left 16 35062) x) = run 20 (ev (right 16 35062) x) := row 16 35062 20 (by decide) x
theorem bridge_85 (x : Nat) : run 20 (ev (left 16 18241) x) = run 20 (ev (right 16 18241) x) := row 16 18241 20 (by decide) x
theorem bridge_86 (x : Nat) : run 20 (ev (left 16 37921) x) = run 20 (ev (right 16 37921) x) := row 16 37921 20 (by decide) x
theorem bridge_87 (x : Nat) : run 20 (ev (left 16 43235) x) = run 20 (ev (right 16 43235) x) := row 16 43235 20 (by decide) x
theorem bridge_88 (x : Nat) : run 20 (ev (left 16 30123) x) = run 20 (ev (right 16 30123) x) := row 16 30123 20 (by decide) x
theorem bridge_89 (x : Nat) : run 20 (ev (left 16 25515) x) = run 20 (ev (right 16 25515) x) := row 16 25515 20 (by decide) x
theorem bridge_90 (x : Nat) : run 20 (ev (left 16 23579) x) = run 20 (ev (right 16 23579) x) := row 16 23579 20 (by decide) x
theorem bridge_91 (x : Nat) : run 20 (ev (left 16 61275) x) = run 20 (ev (right 16 61275) x) := row 16 61275 20 (by decide) x
theorem bridge_92 (x : Nat) : run 20 (ev (left 16 263) x) = run 20 (ev (right 16 263) x) := row 16 263 20 (by decide) x
theorem bridge_93 (x : Nat) : run 20 (ev (left 16 8071) x) = run 20 (ev (right 16 8071) x) := row 16 8071 20 (by decide) x
theorem bridge_94 (x : Nat) : run 20 (ev (left 16 41511) x) = run 20 (ev (right 16 41511) x) := row 16 41511 20 (by decide) x
theorem bridge_95 (x : Nat) : run 20 (ev (left 16 59943) x) = run 20 (ev (right 16 59943) x) := row 16 59943 20 (by decide) x
theorem bridge_96 (x : Nat) : run 20 (ev (left 16 27943) x) = run 20 (ev (right 16 27943) x) := row 16 27943 20 (by decide) x
theorem bridge_97 (x : Nat) : run 20 (ev (left 16 29479) x) = run 20 (ev (right 16 29479) x) := row 16 29479 20 (by decide) x
theorem bridge_98 (x : Nat) : run 20 (ev (left 16 59303) x) = run 20 (ev (right 16 59303) x) := row 16 59303 20 (by decide) x
theorem bridge_99 (x : Nat) : run 20 (ev (left 16 17431) x) = run 20 (ev (right 16 17431) x) := row 16 17431 20 (by decide) x
theorem bridge_100 (x : Nat) : run 20 (ev (left 16 64535) x) = run 20 (ev (right 16 64535) x) := row 16 64535 20 (by decide) x
theorem bridge_101 (x : Nat) : run 20 (ev (left 16 52503) x) = run 20 (ev (right 16 52503) x) := row 16 52503 20 (by decide) x
theorem bridge_102 (x : Nat) : run 20 (ev (left 16 50967) x) = run 20 (ev (right 16 50967) x) := row 16 50967 20 (by decide) x
theorem bridge_103 (x : Nat) : run 20 (ev (left 16 16791) x) = run 20 (ev (right 16 16791) x) := row 16 16791 20 (by decide) x
theorem bridge_104 (x : Nat) : run 20 (ev (left 16 37975) x) = run 20 (ev (right 16 37975) x) := row 16 37975 20 (by decide) x
theorem bridge_105 (x : Nat) : run 20 (ev (left 16 39511) x) = run 20 (ev (right 16 39511) x) := row 16 39511 20 (by decide) x
theorem bridge_106 (x : Nat) : run 20 (ev (left 16 4439) x) = run 20 (ev (right 16 4439) x) := row 16 4439 20 (by decide) x
theorem bridge_107 (x : Nat) : run 20 (ev (left 16 51543) x) = run 20 (ev (right 16 51543) x) := row 16 51543 20 (by decide) x
theorem bridge_108 (x : Nat) : run 20 (ev (left 16 63191) x) = run 20 (ev (right 16 63191) x) := row 16 63191 20 (by decide) x
theorem bridge_109 (x : Nat) : run 20 (ev (left 16 27095) x) = run 20 (ev (right 16 27095) x) := row 16 27095 20 (by decide) x
theorem bridge_110 (x : Nat) : run 20 (ev (left 16 5591) x) = run 20 (ev (right 16 5591) x) := row 16 5591 20 (by decide) x
theorem bridge_111 (x : Nat) : run 20 (ev (left 16 64471) x) = run 20 (ev (right 16 64471) x) := row 16 64471 20 (by decide) x
theorem bridge_112 (x : Nat) : run 20 (ev (left 16 57655) x) = run 20 (ev (right 16 57655) x) := row 16 57655 20 (by decide) x
theorem bridge_113 (x : Nat) : run 20 (ev (left 16 58999) x) = run 20 (ev (right 16 58999) x) := row 16 58999 20 (by decide) x
theorem bridge_114 (x : Nat) : run 20 (ev (left 16 44407) x) = run 20 (ev (right 16 44407) x) := row 16 44407 20 (by decide) x
theorem bridge_115 (x : Nat) : run 20 (ev (left 16 6007) x) = run 20 (ev (right 16 6007) x) := row 16 6007 20 (by decide) x
theorem bridge_116 (x : Nat) : run 20 (ev (left 16 61303) x) = run 20 (ev (right 16 61303) x) := row 16 61303 20 (by decide) x
theorem bridge_117 (x : Nat) : run 20 (ev (left 16 63727) x) = run 20 (ev (right 16 63727) x) := row 16 63727 20 (by decide) x
theorem bridge_118 (x : Nat) : run 20 (ev (left 16 32607) x) = run 20 (ev (right 16 32607) x) := row 16 32607 20 (by decide) x
theorem bridge_119 (x : Nat) : run 20 (ev (left 16 13375) x) = run 20 (ev (right 16 13375) x) := row 16 13375 20 (by decide) x
theorem bridge_120 (x : Nat) : run 20 (ev (left 16 18559) x) = run 20 (ev (right 16 18559) x) := row 16 18559 20 (by decide) x
theorem bridge_121 (x : Nat) : run 20 (ev (left 16 18815) x) = run 20 (ev (right 16 18815) x) := row 16 18815 20 (by decide) x
theorem bridge_122 (x : Nat) : run 20 (ev (left 16 13183) x) = run 20 (ev (right 16 13183) x) := row 16 13183 20 (by decide) x
theorem bridge_123 (x : Nat) : run 20 (ev (left 16 52735) x) = run 20 (ev (right 16 52735) x) := row 16 52735 20 (by decide) x

theorem run_add (i j n : Nat) : run (i+j) n = run j (run i n) := by
  induction i generalizing n with
  | zero => simp [run]
  | succ i ih =>
    rw [Nat.succ_add]
    change run (i+j) (T n) = run j (run i (T n))
    exact ih (T n)

def ReachesOne (n : Nat) := ∃ k, run k n = 1

theorem ones_after_even (k : Nat) : run (2*k) 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega, run_add, ih]
    decide

theorem meeting_transfer {n m i j : Nat} (h : run i n = run j m)
    (hm : ReachesOne m) : ReachesOne n := by
  obtain ⟨k,hk⟩ := hm
  have hl : run (k+2*j) m = 1 := by
    rw [run_add, hk, ones_after_even]
  have he : k+2*j = j+(k+2*j-j) := by omega
  rw [he,run_add,← h,← run_add] at hl
  exact ⟨_,hl⟩

theorem collatz_of_smaller_orbit (N : Nat)
    (base : ∀ n, 0 < n → n ≤ N → ReachesOne n)
    (bridge : ∀ n, 0 < n → N < n →
      ∃ m i j, 0 < m ∧ m < n ∧ run i n = run j m) :
    ∀ n, 0 < n → ReachesOne n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hb : n ≤ N
    · exact base n hn hb
    · obtain ⟨m,i,j,hm,hlt,hmeet⟩ := bridge n hn (by omega)
      exact meeting_transfer hmeet (ih m hlt hm)

#print axioms collatz_of_smaller_orbit

#print axioms bridge_1
#print axioms bridge_123
#print axioms bridge_2
#print axioms bridge_3
#print axioms bridge_4
#print axioms bridge_5
#print axioms bridge_6
#print axioms bridge_7
#print axioms bridge_8
#print axioms bridge_9
#print axioms bridge_10
#print axioms bridge_11
#print axioms bridge_12
#print axioms bridge_13
#print axioms bridge_14
#print axioms bridge_15
#print axioms bridge_16
#print axioms bridge_17
#print axioms bridge_18
#print axioms bridge_19
#print axioms bridge_20
#print axioms bridge_21
#print axioms bridge_22
#print axioms bridge_23
#print axioms bridge_24
#print axioms bridge_25
#print axioms bridge_26
#print axioms bridge_27
#print axioms bridge_28
#print axioms bridge_29
#print axioms bridge_30
#print axioms bridge_31
#print axioms bridge_32
#print axioms bridge_33
#print axioms bridge_34
#print axioms bridge_35
#print axioms bridge_36
#print axioms bridge_37
#print axioms bridge_38
#print axioms bridge_39
#print axioms bridge_40
#print axioms bridge_41
#print axioms bridge_42
#print axioms bridge_43
#print axioms bridge_44
#print axioms bridge_45
#print axioms bridge_46
#print axioms bridge_47
#print axioms bridge_48
#print axioms bridge_49
#print axioms bridge_50
#print axioms bridge_51
#print axioms bridge_52
#print axioms bridge_53
#print axioms bridge_54
#print axioms bridge_55
#print axioms bridge_56
#print axioms bridge_57
#print axioms bridge_58
#print axioms bridge_59
#print axioms bridge_60
#print axioms bridge_61
#print axioms bridge_62
#print axioms bridge_63
#print axioms bridge_64
#print axioms bridge_65
#print axioms bridge_66
#print axioms bridge_67
#print axioms bridge_68
#print axioms bridge_69
#print axioms bridge_70
#print axioms bridge_71
#print axioms bridge_72
#print axioms bridge_73
#print axioms bridge_74
#print axioms bridge_75
#print axioms bridge_76
#print axioms bridge_77
#print axioms bridge_78
#print axioms bridge_79
#print axioms bridge_80
#print axioms bridge_81
#print axioms bridge_82
#print axioms bridge_83
#print axioms bridge_84
#print axioms bridge_85
#print axioms bridge_86
#print axioms bridge_87
#print axioms bridge_88
#print axioms bridge_89
#print axioms bridge_90
#print axioms bridge_91
#print axioms bridge_92
#print axioms bridge_93
#print axioms bridge_94
#print axioms bridge_95
#print axioms bridge_96
#print axioms bridge_97
#print axioms bridge_98
#print axioms bridge_99
#print axioms bridge_100
#print axioms bridge_101
#print axioms bridge_102
#print axioms bridge_103
#print axioms bridge_104
#print axioms bridge_105
#print axioms bridge_106
#print axioms bridge_107
#print axioms bridge_108
#print axioms bridge_109
#print axioms bridge_110
#print axioms bridge_111
#print axioms bridge_112
#print axioms bridge_113
#print axioms bridge_114
#print axioms bridge_115
#print axioms bridge_116
#print axioms bridge_117
#print axioms bridge_118
#print axioms bridge_119
#print axioms bridge_120
#print axioms bridge_121
#print axioms bridge_122
end CollatzBridgeCensus
