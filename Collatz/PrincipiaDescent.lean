import Collatz.Engine

/-! Forward-descent certificates from the exact finite M6 table.
No upstream sparse membership or uniform termination is assumed.
The generic result applies to any shortcut-invariant predicate whose
positive labels in the stated interval agree with its label at 1. -/
namespace Collatz.PrincipiaDescent

structure Certificate where
  parent : ℕ
  leftSteps : ℕ
  leftEnd : ℕ
  rightSteps : ℕ
  rightEnd : ℕ

def Valid (c : Certificate) : Prop :=
  0 < c.leftEnd ∧ 196609 * c.leftEnd ≤ c.parent ∧
  0 < c.rightEnd ∧ 196609 * c.rightEnd ≤ c.parent ∧
  collatzStep^[c.leftSteps] c.parent = c.leftEnd ∧
  collatzStep^[c.rightSteps] (9 * c.parent - 1) = c.rightEnd

private theorem iterLabel {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    {n x y : ℕ} (h : collatzStep^[n] x = y) : P x ↔ P y := by
  subst y
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (hp x).trans ih

/-- The local payment rule, independent of sparse admission and upstream Lean. -/
theorem comparison_of_valid {P : ℕ → Prop} {c : Certificate}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (paid : ∀ x, 0 < x → 196609 * x ≤ c.parent → (P x ↔ P 1))
    (hc : Valid c) :
    P c.parent ↔ P (9 * c.parent - 1) := by
  rcases hc with ⟨hl, hbl, hr, hbr, el, er⟩
  exact (iterLabel hp el).trans ((paid c.leftEnd hl hbl).trans
    ((paid c.rightEnd hr hbr).symm.trans (iterLabel hp er).symm))

-- Closed arithmetic only: kernel reduction via decide, not native_decide.
set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem m6_j_640 : Valid ⟨2952298, 42, 10, 64, 11⟩ := by
  unfold Valid
  decide

theorem m6_j_741 : Valid ⟨3417706, 93, 10, 94, 14⟩ := by
  unfold Valid
  decide

theorem m6_j_873 : Valid ⟨4025962, 70, 20, 164, 14⟩ := by
  unfold Valid
  decide

theorem m6_j_984 : Valid ⟨4537450, 77, 14, 48, 19⟩ := by
  unfold Valid
  decide

theorem m6_j_1014 : Valid ⟨4675690, 89, 23, 181, 23⟩ := by
  unfold Valid
  decide

theorem m6_j_2368 : Valid ⟨10914922, 64, 41, 56, 43⟩ := by
  unfold Valid
  decide

theorem m6_j_2433 : Valid ⟨11214442, 61, 38, 61, 38⟩ := by
  unfold Valid
  decide

theorem m6_j_2817 : Valid ⟨12983914, 91, 47, 91, 47⟩ := by
  unfold Valid
  decide

theorem m6_j_3000 : Valid ⟨13827178, 86, 61, 59, 61⟩ := by
  unfold Valid
  decide

theorem m6_j_3960 : Valid ⟨18250858, 61, 61, 81, 92⟩ := by
  unfold Valid
  decide

theorem m6_j_4096 : Valid ⟨18877546, 70, 89, 94, 77⟩ := by
  unfold Valid
  decide

theorem m6_j_4341 : Valid ⟨20006506, 96, 61, 213, 74⟩ := by
  unfold Valid
  decide

theorem m6_j_5349 : Valid ⟨24651370, 53, 86, 80, 83⟩ := by
  unfold Valid
  decide

theorem m6_j_5392 : Valid ⟨24849514, 43, 122, 81, 125⟩ := by
  unfold Valid
  decide

theorem m6_j_5592 : Valid ⟨25771114, 108, 125, 118, 89⟩ := by
  unfold Valid
  decide

theorem m6_j_5733 : Valid ⟨26420842, 70, 125, 78, 119⟩ := by
  unfold Valid
  decide

theorem m6_j_5976 : Valid ⟨27540586, 116, 127, 116, 127⟩ := by
  unfold Valid
  decide

theorem m6_j_6117 : Valid ⟨28190314, 42, 92, 80, 95⟩ := by
  unfold Valid
  decide

theorem m6_j_6390 : Valid ⟨29448298, 51, 137, 75, 118⟩ := by
  unfold Valid
  decide

theorem m6_j_7158 : Valid ⟨32987242, 56, 130, 105, 142⟩ := by
  unfold Valid
  decide

theorem m6_j_7617 : Valid ⟨35102314, 66, 98, 78, 157⟩ := by
  unfold Valid
  decide

theorem m6_j_7736 : Valid ⟨35650666, 61, 118, 105, 154⟩ := by
  unfold Valid
  decide

theorem m6_j_7920 : Valid ⟨36498538, 61, 122, 77, 109⟩ := by
  unfold Valid
  decide

theorem m6_j_7926 : Valid ⟨36526186, 39, 106, 70, 173⟩ := by
  unfold Valid
  decide

theorem m6_j_7941 : Valid ⟨36595306, 70, 173, 110, 133⟩ := by
  unfold Valid
  decide

theorem m6_j_8438 : Valid ⟨38885482, 77, 116, 77, 116⟩ := by
  unfold Valid
  decide

theorem m6_j_8600 : Valid ⟨39631978, 40, 173, 162, 178⟩ := by
  unfold Valid
  decide

theorem m6_j_8760 : Valid ⟨40369258, 66, 113, 86, 172⟩ := by
  unfold Valid
  decide

theorem m6_j_9345 : Valid ⟨43064938, 56, 169, 151, 181⟩ := by
  unfold Valid
  decide

theorem m6_j_9765 : Valid ⟨45000298, 47, 124, 151, 190⟩ := by
  unfold Valid
  decide

theorem m6_j_10533 : Valid ⟨48539242, 51, 226, 88, 155⟩ := by
  unfold Valid
  decide

theorem m6_j_11008 : Valid ⟨50728042, 70, 239, 70, 239⟩ := by
  unfold Valid
  decide

theorem m6_j_11493 : Valid ⟨52962922, 47, 146, 102, 203⟩ := by
  unfold Valid
  decide

theorem m6_j_11736 : Valid ⟨54082666, 88, 173, 91, 194⟩ := by
  unfold Valid
  decide

theorem m6_j_12304 : Valid ⟨56700010, 81, 286, 159, 226⟩ := by
  unfold Valid
  decide

theorem m6_j_13029 : Valid ⟨60040810, 62, 298, 75, 239⟩ := by
  unfold Valid
  decide

theorem m6_j_13168 : Valid ⟨60681322, 24, 293, 148, 227⟩ := by
  unfold Valid
  decide

theorem m6_j_13752 : Valid ⟨63372394, 59, 280, 108, 307⟩ := by
  unfold Valid
  decide

theorem m6_j_13953 : Valid ⟨64298602, 59, 284, 97, 292⟩ := by
  unfold Valid
  decide

theorem m6_j_14136 : Valid ⟨65141866, 74, 173, 70, 307⟩ := by
  unfold Valid
  decide

theorem m6_j_14328 : Valid ⟨66026602, 77, 197, 51, 307⟩ := by
  unfold Valid
  decide

theorem m6_j_14464 : Valid ⟨66653290, 36, 172, 70, 314⟩ := by
  unfold Valid
  decide

theorem m6_j_15960 : Valid ⟨73546858, 80, 248, 62, 365⟩ := by
  unfold Valid
  decide

theorem m6_j_16374 : Valid ⟨75454570, 67, 316, 99, 257⟩ := by
  unfold Valid
  decide

theorem m6_j_16624 : Valid ⟨76606570, 64, 286, 51, 356⟩ := by
  unfold Valid
  decide

theorem m6_j_17880 : Valid ⟨82394218, 67, 346, 64, 307⟩ := by
  unfold Valid
  decide

theorem m6_j_18369 : Valid ⟨84647530, 43, 415, 43, 415⟩ := by
  unfold Valid
  decide

theorem m6_j_18552 : Valid ⟨85490794, 36, 221, 81, 430⟩ := by
  unfold Valid
  decide

theorem m6_j_19512 : Valid ⟨89914474, 51, 418, 66, 251⟩ := by
  unfold Valid
  decide

theorem m6_j_20280 : Valid ⟨93453418, 36, 241, 48, 386⟩ := by
  unfold Valid
  decide

theorem m6_j_20389 : Valid ⟨93955690, 40, 409, 69, 295⟩ := by
  unfold Valid
  decide

theorem m6_j_20472 : Valid ⟨94338154, 42, 308, 180, 286⟩ := by
  unfold Valid
  decide

theorem m6_j_21376 : Valid ⟨98503786, 48, 407, 45, 362⟩ := by
  unfold Valid
  decide

theorem m6_j_21560 : Valid ⟨99351658, 50, 308, 62, 493⟩ := by
  unfold Valid
  decide

theorem m6_j_22776 : Valid ⟨104954986, 32, 481, 161, 314⟩ := by
  unfold Valid
  decide

theorem m6_j_23909 : Valid ⟨110175850, 56, 433, 135, 514⟩ := by
  unfold Valid
  decide

theorem m6_j_24024 : Valid ⟨110705770, 62, 550, 137, 388⟩ := by
  unfold Valid
  decide

theorem m6_j_24312 : Valid ⟨112032874, 39, 325, 77, 334⟩ := by
  unfold Valid
  decide

theorem m6_j_25173 : Valid ⟨116000362, 115, 356, 58, 341⟩ := by
  unfold Valid
  decide

theorem m6_j_28288 : Valid ⟨130354282, 45, 479, 64, 485⟩ := by
  unfold Valid
  decide

theorem m6_j_28677 : Valid ⟨132146794, 77, 394, 77, 394⟩ := by
  unfold Valid
  decide

theorem m6_j_28920 : Valid ⟨133266538, 89, 637, 78, 596⟩ := by
  unfold Valid
  decide

theorem m6_j_29304 : Valid ⟨135036010, 51, 628, 55, 353⟩ := by
  unfold Valid
  decide

theorem m6_j_29496 : Valid ⟨135920746, 62, 676, 200, 628⟩ := by
  unfold Valid
  decide

theorem m6_j_30016 : Valid ⟨138316906, 58, 407, 86, 587⟩ := by
  unfold Valid
  decide

theorem m6_j_30448 : Valid ⟨140307562, 36, 362, 85, 397⟩ := by
  unfold Valid
  decide

theorem m6_j_31248 : Valid ⟨143993962, 48, 595, 93, 388⟩ := by
  unfold Valid
  decide

theorem m6_j_31734 : Valid ⟨146233450, 75, 581, 48, 604⟩ := by
  unfold Valid
  decide

theorem m6_j_32772 : Valid ⟨151016554, 81, 760, 81, 760⟩ := by
  unfold Valid
  decide

theorem m6_j_35064 : Valid ⟨161578090, 51, 751, 123, 470⟩ := by
  unfold Valid
  decide

theorem m6_j_35200 : Valid ⟨162204778, 67, 679, 62, 805⟩ := by
  unfold Valid
  decide

theorem m6_j_38656 : Valid ⟨178130026, 85, 505, 85, 505⟩ := by
  unfold Valid
  decide

theorem m6_j_39024 : Valid ⟨179825770, 36, 464, 89, 859⟩ := by
  unfold Valid
  decide

theorem m6_j_39288 : Valid ⟨181042282, 48, 748, 126, 592⟩ := by
  unfold Valid
  decide

theorem m6_j_40816 : Valid ⟨188083306, 45, 691, 81, 946⟩ := by
  unfold Valid
  decide

theorem m6_j_41880 : Valid ⟨192986218, 47, 532, 135, 901⟩ := by
  unfold Valid
  decide

theorem m6_j_42112 : Valid ⟨194055274, 43, 950, 74, 514⟩ := by
  unfold Valid
  decide

theorem m6_j_43113 : Valid ⟨198667882, 34, 683, 180, 602⟩ := by
  unfold Valid
  decide

theorem m6_j_44272 : Valid ⟨204008554, 32, 935, 162, 914⟩ := by
  unfold Valid
  decide

theorem m6_j_44856 : Valid ⟨206699626, 36, 533, 69, 649⟩ := by
  unfold Valid
  decide

theorem m6_j_46864 : Valid ⟨215952490, 45, 793, 143, 955⟩ := by
  unfold Valid
  decide

theorem m6_j_47233 : Valid ⟨217652842, 55, 569, 94, 877⟩ := by
  unfold Valid
  decide

theorem m6_j_49024 : Valid ⟨225905770, 64, 841, 66, 631⟩ := by
  unfold Valid
  decide

theorem m6_j_49473 : Valid ⟨227974762, 55, 596, 164, 766⟩ := by
  unfold Valid
  decide

theorem m6_j_49656 : Valid ⟨228818026, 112, 623, 51, 1063⟩ := by
  unfold Valid
  decide

theorem m6_j_50616 : Valid ⟨233241706, 51, 1084, 83, 880⟩ := by
  unfold Valid
  decide

theorem m6_j_51184 : Valid ⟨235859050, 32, 1081, 75, 938⟩ := by
  unfold Valid
  decide

theorem m6_j_52632 : Valid ⟨242531434, 24, 1171, 75, 964⟩ := by
  unfold Valid
  decide

theorem m6_j_52824 : Valid ⟨243416170, 55, 637, 78, 1090⟩ := by
  unfold Valid
  decide

theorem m6_j_53505 : Valid ⟨246554218, 58, 725, 72, 871⟩ := by
  unfold Valid
  decide

theorem m6_j_54006 : Valid ⟨248862826, 43, 1219, 97, 1129⟩ := by
  unfold Valid
  decide

theorem m6_j_55416 : Valid ⟨255360106, 34, 878, 67, 1069⟩ := by
  unfold Valid
  decide

theorem m6_j_55936 : Valid ⟨257756266, 28, 700, 61, 853⟩ := by
  unfold Valid
  decide

theorem m6_j_56310 : Valid ⟨259479658, 59, 1145, 69, 815⟩ := by
  unfold Valid
  decide

theorem m6_j_58200 : Valid ⟨268188778, 74, 712, 59, 1183⟩ := by
  unfold Valid
  decide

theorem m6_j_60408 : Valid ⟨278363242, 64, 1036, 85, 788⟩ := by
  unfold Valid
  decide

theorem m6_j_61552 : Valid ⟨283634794, 51, 1318, 143, 1256⟩ := by
  unfold Valid
  decide

theorem m6_j_62424 : Valid ⟨287652970, 56, 1129, 89, 1373⟩ := by
  unfold Valid
  decide

theorem m6_j_62785 : Valid ⟨289316458, 126, 946, 91, 1036⟩ := by
  unfold Valid
  decide

theorem m6_j_64576 : Valid ⟨297569386, 53, 1037, 75, 1183⟩ := by
  unfold Valid
  decide

theorem m6_j_64641 : Valid ⟨297868906, 107, 961, 107, 961⟩ := by
  unfold Valid
  decide

theorem m6_j_68032 : Valid ⟨313494634, 102, 1199, 75, 1246⟩ := by
  unfold Valid
  decide

theorem m6_j_68464 : Valid ⟨315485290, 31, 964, 80, 1058⟩ := by
  unfold Valid
  decide

theorem m6_j_68545 : Valid ⟨315858538, 113, 1291, 96, 955⟩ := by
  unfold Valid
  decide

theorem m6_j_68598 : Valid ⟨316102762, 50, 979, 115, 968⟩ := by
  unfold Valid
  decide

theorem m6_j_69760 : Valid ⟨321457258, 67, 1346, 96, 971⟩ := by
  unfold Valid
  decide

theorem m6_j_70128 : Valid ⟨323153002, 32, 1481, 70, 1522⟩ := by
  unfold Valid
  decide

theorem m6_j_70785 : Valid ⟨326180458, 75, 1297, 58, 959⟩ := by
  unfold Valid
  decide

theorem m6_j_71488 : Valid ⟨329419882, 64, 1226, 64, 1226⟩ := by
  unfold Valid
  decide

theorem m6_j_71920 : Valid ⟨331410538, 40, 1442, 70, 1561⟩ := by
  unfold Valid
  decide

theorem m6_j_74742 : Valid ⟨344414314, 70, 1622, 101, 878⟩ := by
  unfold Valid
  decide

theorem m6_j_75888 : Valid ⟨349695082, 32, 1603, 83, 1319⟩ := by
  unfold Valid
  decide

theorem m6_j_76672 : Valid ⟨353307754, 132, 1463, 94, 1424⟩ := by
  unfold Valid
  decide

theorem m6_j_78337 : Valid ⟨360980074, 53, 1258, 124, 1576⟩ := by
  unfold Valid
  decide

theorem m6_j_78832 : Valid ⟨363261034, 43, 1778, 140, 1427⟩ := by
  unfold Valid
  decide

theorem m6_j_80112 : Valid ⟨369159274, 99, 1256, 146, 1837⟩ := by
  unfold Valid
  decide

theorem m6_j_80577 : Valid ⟨371301994, 50, 1150, 107, 1198⟩ := by
  unfold Valid
  decide

theorem m6_j_81424 : Valid ⟨375204970, 80, 1258, 83, 1415⟩ := by
  unfold Valid
  decide

theorem m6_j_81856 : Valid ⟨377195626, 121, 1463, 77, 1124⟩ := by
  unfold Valid
  decide

theorem m6_j_83584 : Valid ⟨385158250, 88, 1226, 70, 1814⟩ := by
  unfold Valid
  decide

theorem m6_j_85312 : Valid ⟨393120874, 53, 1370, 66, 1097⟩ := by
  unfold Valid
  decide

theorem m6_j_89200 : Valid ⟨411036778, 51, 1910, 113, 1679⟩ := by
  unfold Valid
  decide

theorem m6_j_90001 : Valid ⟨414727786, 70, 1954, 64, 1543⟩ := by
  unfold Valid
  decide

theorem m6_j_90561 : Valid ⟨417308266, 78, 1867, 129, 1535⟩ := by
  unfold Valid
  decide

theorem m6_j_92224 : Valid ⟨424971370, 78, 1901, 72, 1501⟩ := by
  unfold Valid
  decide

theorem m6_j_97408 : Valid ⟨448859242, 28, 1219, 91, 1607⟩ := by
  unfold Valid
  decide

theorem m6_j_97777 : Valid ⟨450559594, 96, 1361, 51, 2093⟩ := by
  unfold Valid
  decide

theorem m6_j_99329 : Valid ⟨457711210, 43, 2240, 121, 1774⟩ := by
  unfold Valid
  decide

theorem m6_j_99568 : Valid ⟨458812522, 40, 1996, 62, 2276⟩ := by
  unfold Valid
  decide

theorem m6_j_100848 : Valid ⟨464710762, 85, 1315, 69, 1459⟩ := by
  unfold Valid
  decide

theorem m6_j_101616 : Valid ⟨468249706, 56, 1837, 59, 2065⟩ := by
  unfold Valid
  decide

theorem m6_j_102160 : Valid ⟨470756458, 99, 1600, 135, 2192⟩ := by
  unfold Valid
  decide

theorem m6_j_102756 : Valid ⟨473502826, 121, 1837, 121, 1837⟩ := by
  unfold Valid
  decide

theorem m6_j_104320 : Valid ⟨480709738, 51, 2234, 143, 2125⟩ := by
  unfold Valid
  decide

theorem m6_j_107760 : Valid ⟨496561258, 43, 2431, 83, 1874⟩ := by
  unfold Valid
  decide

theorem m6_j_115201 : Valid ⟨530849386, 83, 2002, 112, 1445⟩ := by
  unfold Valid
  decide

theorem m6_j_115984 : Valid ⟨534457450, 34, 1837, 97, 2422⟩ := by
  unfold Valid
  decide

theorem m6_j_117441 : Valid ⟨541171306, 77, 1613, 148, 2018⟩ := by
  unfold Valid
  decide

theorem m6_j_119286 : Valid ⟨549673066, 56, 2155, 99, 1868⟩ := by
  unfold Valid
  decide

theorem m6_j_121473 : Valid ⟨559750762, 101, 1427, 66, 1562⟩ := by
  unfold Valid
  decide

theorem m6_j_121600 : Valid ⟨560335978, 162, 2512, 48, 2314⟩ := by
  unfold Valid
  decide

theorem m6_j_124993 : Valid ⟨575970922, 50, 1784, 137, 2012⟩ := by
  unfold Valid
  decide

theorem m6_j_125056 : Valid ⟨576261226, 61, 1906, 58, 1694⟩ := by
  unfold Valid
  decide

theorem m6_j_127216 : Valid ⟨586214506, 45, 2152, 55, 1532⟩ := by
  unfold Valid
  decide

theorem m6_j_127233 : Valid ⟨586292842, 96, 1771, 55, 1532⟩ := by
  unfold Valid
  decide

theorem m6_j_130806 : Valid ⟨602757226, 51, 2801, 66, 1682⟩ := by
  unfold Valid
  decide

theorem m6_j_132336 : Valid ⟨609807466, 34, 2096, 83, 2300⟩ := by
  unfold Valid
  decide

theorem m6_j_137584 : Valid ⟨633990250, 59, 2797, 72, 2239⟩ := by
  unfold Valid
  decide

theorem m6_j_145398 : Valid ⟨669997162, 70, 3155, 104, 1921⟩ := by
  unfold Valid
  decide

theorem m6_j_147952 : Valid ⟨681765994, 42, 2225, 175, 2446⟩ := by
  unfold Valid
  decide

theorem m6_j_151408 : Valid ⟨697691242, 28, 1895, 58, 2051⟩ := by
  unfold Valid
  decide

theorem m6_j_156150 : Valid ⟨719542378, 58, 2116, 74, 1906⟩ := by
  unfold Valid
  decide

theorem m6_j_156912 : Valid ⟨723053674, 36, 1864, 69, 2270⟩ := by
  unfold Valid
  decide

theorem m6_j_158320 : Valid ⟨729541738, 37, 2821, 75, 2899⟩ := by
  unfold Valid
  decide

theorem m6_j_159985 : Valid ⟨737214058, 81, 3707, 121, 2857⟩ := by
  unfold Valid
  decide

theorem m6_j_161776 : Valid ⟨745466986, 29, 3037, 75, 2962⟩ := by
  unfold Valid
  decide

theorem m6_j_163056 : Valid ⟨751365226, 97, 3406, 70, 3538⟩ := by
  unfold Valid
  decide

theorem m6_j_166134 : Valid ⟨765548650, 45, 2810, 108, 3704⟩ := by
  unfold Valid
  decide

theorem m6_j_168688 : Valid ⟨777317482, 47, 2140, 62, 3856⟩ := by
  unfold Valid
  decide

theorem m6_j_169200 : Valid ⟨779676778, 34, 2680, 102, 2981⟩ := by
  unfold Valid
  decide

theorem m6_j_175344 : Valid ⟨807988330, 40, 3515, 96, 2441⟩ := by
  unfold Valid
  decide

theorem m6_j_175600 : Valid ⟨809167978, 88, 2575, 94, 3259⟩ := by
  unfold Valid
  decide

theorem m6_j_179056 : Valid ⟨825093226, 39, 2393, 140, 3241⟩ := by
  unfold Valid
  decide

theorem m6_j_182262 : Valid ⟨839866474, 89, 4009, 78, 3754⟩ := by
  unfold Valid
  decide

theorem m6_j_182512 : Valid ⟨841018474, 59, 3709, 97, 3811⟩ := by
  unfold Valid
  decide

theorem m6_j_188150 : Valid ⟨866998378, 58, 2549, 88, 2759⟩ := by
  unfold Valid
  decide

theorem m6_j_192016 : Valid ⟨884812906, 53, 3083, 148, 3299⟩ := by
  unfold Valid
  decide

theorem m6_j_193014 : Valid ⟨889411690, 51, 4132, 74, 2356⟩ := by
  unfold Valid
  decide

theorem m6_j_194550 : Valid ⟨896489578, 56, 3514, 137, 3130⟩ := by
  unfold Valid
  decide

theorem m6_j_198928 : Valid ⟨916663402, 69, 2878, 107, 2957⟩ := by
  unfold Valid
  decide

theorem m6_j_205840 : Valid ⟨948513898, 85, 2683, 121, 3676⟩ := by
  unfold Valid
  decide

theorem m6_j_208374 : Valid ⟨960190570, 40, 4178, 72, 3391⟩ := by
  unfold Valid
  decide

theorem m6_j_210160 : Valid ⟨968420458, 40, 4213, 91, 3467⟩ := by
  unfold Valid
  decide

theorem m6_j_212752 : Valid ⟨980364394, 53, 3416, 146, 4874⟩ := by
  unfold Valid
  decide

theorem m6_j_214417 : Valid ⟨988036714, 64, 3676, 101, 2518⟩ := by
  unfold Valid
  decide

theorem m6_j_219664 : Valid ⟨1012214890, 86, 4295, 86, 4295⟩ := by
  unfold Valid
  decide

theorem m6_j_222193 : Valid ⟨1023868522, 94, 4124, 102, 3914⟩ := by
  unfold Valid
  decide

theorem m6_j_223984 : Valid ⟨1032121450, 28, 2803, 115, 3161⟩ := by
  unfold Valid
  decide

theorem m6_j_226576 : Valid ⟨1044065386, 53, 3638, 115, 3197⟩ := by
  unfold Valid
  decide

theorem m6_j_226806 : Valid ⟨1045125226, 69, 3281, 55, 2731⟩ := by
  unfold Valid
  decide

theorem m6_j_228342 : Valid ⟨1052203114, 59, 4640, 45, 3862⟩ := by
  unfold Valid
  decide

theorem m6_j_234352 : Valid ⟨1079897194, 40, 4699, 86, 4582⟩ := by
  unfold Valid
  decide

theorem m6_j_240630 : Valid ⟨1108826218, 48, 4579, 62, 5501⟩ := by
  unfold Valid
  decide

theorem m6_j_242934 : Valid ⟨1119443050, 56, 4388, 66, 3124⟩ := by
  unfold Valid
  decide

theorem m6_j_244470 : Valid ⟨1126520938, 78, 5036, 97, 5104⟩ := by
  unfold Valid
  decide

theorem m6_j_244720 : Valid ⟨1127672938, 64, 4196, 108, 5456⟩ := by
  unfold Valid
  decide

theorem m6_j_255222 : Valid ⟨1176066154, 81, 5914, 115, 3601⟩ := by
  unfold Valid
  decide

theorem m6_j_269814 : Valid ⟨1243306090, 86, 5276, 80, 4168⟩ := by
  unfold Valid
  decide

theorem m6_j_280080 : Valid ⟨1290611818, 107, 4163, 94, 5198⟩ := by
  unfold Valid
  decide

theorem m6_j_280566 : Valid ⟨1292851306, 47, 3559, 153, 4067⟩ := by
  unfold Valid
  decide

theorem m6_j_302608 : Valid ⟨1394420842, 67, 5837, 162, 6247⟩ := by
  unfold Valid
  decide

theorem m6_j_317430 : Valid ⟨1462720618, 45, 5369, 88, 4655⟩ := by
  unfold Valid
  decide

theorem m6_j_331254 : Valid ⟨1526421610, 36, 3935, 89, 7286⟩ := by
  unfold Valid
  decide

theorem m6_j_332022 : Valid ⟨1529960554, 58, 4498, 75, 6079⟩ := by
  unfold Valid
  decide

theorem m6_j_337168 : Valid ⟨1553673322, 70, 7316, 93, 4172⟩ := by
  unfold Valid
  decide

theorem m6_j_342774 : Valid ⟨1579505770, 40, 6871, 162, 7075⟩ := by
  unfold Valid
  decide

theorem m6_j_346609 : Valid ⟨1597177450, 140, 6274, 102, 6106⟩ := by
  unfold Valid
  decide

theorem m6_j_371728 : Valid ⟨1712925802, 48, 7073, 127, 8401⟩ := by
  unfold Valid
  decide

theorem m6_j_374262 : Valid ⟨1724602474, 42, 5627, 69, 5414⟩ := by
  unfold Valid
  decide

theorem m6_j_379638 : Valid ⟨1749375082, 53, 6095, 62, 8678⟩ := by
  unfold Valid
  decide

theorem m6_j_389622 : Valid ⟨1795381354, 67, 7516, 81, 9028⟩ := by
  unfold Valid
  decide

theorem m6_j_394230 : Valid ⟨1816615018, 61, 6008, 118, 6257⟩ := by
  unfold Valid
  decide

theorem m6_j_394998 : Valid ⟨1820153962, 59, 8026, 148, 6787⟩ := by
  unfold Valid
  decide

theorem m6_j_404982 : Valid ⟨1866160234, 28, 5068, 78, 8341⟩ := by
  unfold Valid
  decide

theorem m6_j_413200 : Valid ⟨1904028778, 51, 8845, 134, 5909⟩ := by
  unfold Valid
  decide

theorem m6_j_413430 : Valid ⟨1905088618, 102, 7283, 211, 9364⟩ := by
  unfold Valid
  decide

theorem m6_j_421110 : Valid ⟨1940478058, 83, 7318, 83, 7318⟩ := by
  unfold Valid
  decide

theorem m6_j_427024 : Valid ⟨1967729770, 132, 8143, 74, 5212⟩ := by
  unfold Valid
  decide

theorem m6_j_427254 : Valid ⟨1968789610, 70, 9271, 108, 9526⟩ := by
  unfold Valid
  decide

theorem m6_j_429558 : Valid ⟨1979406442, 43, 9688, 85, 5599⟩ := by
  unfold Valid
  decide

theorem m6_j_431094 : Valid ⟨1986484330, 50, 6152, 94, 8000⟩ := by
  unfold Valid
  decide

theorem m6_j_435702 : Valid ⟨2007717994, 77, 5983, 40, 8734⟩ := by
  unfold Valid
  decide

theorem m6_j_441846 : Valid ⟨2036029546, 61, 6734, 77, 6067⟩ := by
  unfold Valid
  decide

theorem m6_j_447990 : Valid ⟨2064341098, 31, 6307, 59, 9103⟩ := by
  unfold Valid
  decide

theorem m6_j_454672 : Valid ⟨2095131754, 126, 6850, 89, 10001⟩ := by
  unfold Valid
  decide

theorem m6_j_456438 : Valid ⟨2103269482, 177, 5659, 177, 5659⟩ := by
  unfold Valid
  decide

theorem m6_j_468496 : Valid ⟨2158832746, 72, 7625, 113, 8813⟩ := by
  unfold Valid
  decide

theorem m6_j_485366 : Valid ⟨2236569706, 88, 7117, 69, 7021⟩ := by
  unfold Valid
  decide

theorem m6_j_489232 : Valid ⟨2254384234, 47, 6206, 142, 6641⟩ := by
  unfold Valid
  decide

theorem m6_j_503056 : Valid ⟨2318085226, 135, 10792, 89, 11065⟩ := by
  unfold Valid
  decide

theorem m6_j_504054 : Valid ⟨2322684010, 43, 11368, 183, 7909⟩ := by
  unfold Valid
  decide

theorem m6_j_506102 : Valid ⟨2332121194, 70, 10982, 126, 7625⟩ := by
  unfold Valid
  decide

#print axioms comparison_of_valid
#print axioms m6_j_640
#print axioms m6_j_741
#print axioms m6_j_873
#print axioms m6_j_984
#print axioms m6_j_1014
#print axioms m6_j_2368
#print axioms m6_j_2433
#print axioms m6_j_2817
#print axioms m6_j_3000
#print axioms m6_j_3960
#print axioms m6_j_4096
#print axioms m6_j_4341
#print axioms m6_j_5349
#print axioms m6_j_5392
#print axioms m6_j_5592
#print axioms m6_j_5733
#print axioms m6_j_5976
#print axioms m6_j_6117
#print axioms m6_j_6390
#print axioms m6_j_7158
#print axioms m6_j_7617
#print axioms m6_j_7736
#print axioms m6_j_7920
#print axioms m6_j_7926
#print axioms m6_j_7941
#print axioms m6_j_8438
#print axioms m6_j_8600
#print axioms m6_j_8760
#print axioms m6_j_9345
#print axioms m6_j_9765
#print axioms m6_j_10533
#print axioms m6_j_11008
#print axioms m6_j_11493
#print axioms m6_j_11736
#print axioms m6_j_12304
#print axioms m6_j_13029
#print axioms m6_j_13168
#print axioms m6_j_13752
#print axioms m6_j_13953
#print axioms m6_j_14136
#print axioms m6_j_14328
#print axioms m6_j_14464
#print axioms m6_j_15960
#print axioms m6_j_16374
#print axioms m6_j_16624
#print axioms m6_j_17880
#print axioms m6_j_18369
#print axioms m6_j_18552
#print axioms m6_j_19512
#print axioms m6_j_20280
#print axioms m6_j_20389
#print axioms m6_j_20472
#print axioms m6_j_21376
#print axioms m6_j_21560
#print axioms m6_j_22776
#print axioms m6_j_23909
#print axioms m6_j_24024
#print axioms m6_j_24312
#print axioms m6_j_25173
#print axioms m6_j_28288
#print axioms m6_j_28677
#print axioms m6_j_28920
#print axioms m6_j_29304
#print axioms m6_j_29496
#print axioms m6_j_30016
#print axioms m6_j_30448
#print axioms m6_j_31248
#print axioms m6_j_31734
#print axioms m6_j_32772
#print axioms m6_j_35064
#print axioms m6_j_35200
#print axioms m6_j_38656
#print axioms m6_j_39024
#print axioms m6_j_39288
#print axioms m6_j_40816
#print axioms m6_j_41880
#print axioms m6_j_42112
#print axioms m6_j_43113
#print axioms m6_j_44272
#print axioms m6_j_44856
#print axioms m6_j_46864
#print axioms m6_j_47233
#print axioms m6_j_49024
#print axioms m6_j_49473
#print axioms m6_j_49656
#print axioms m6_j_50616
#print axioms m6_j_51184
#print axioms m6_j_52632
#print axioms m6_j_52824
#print axioms m6_j_53505
#print axioms m6_j_54006
#print axioms m6_j_55416
#print axioms m6_j_55936
#print axioms m6_j_56310
#print axioms m6_j_58200
#print axioms m6_j_60408
#print axioms m6_j_61552
#print axioms m6_j_62424
#print axioms m6_j_62785
#print axioms m6_j_64576
#print axioms m6_j_64641
#print axioms m6_j_68032
#print axioms m6_j_68464
#print axioms m6_j_68545
#print axioms m6_j_68598
#print axioms m6_j_69760
#print axioms m6_j_70128
#print axioms m6_j_70785
#print axioms m6_j_71488
#print axioms m6_j_71920
#print axioms m6_j_74742
#print axioms m6_j_75888
#print axioms m6_j_76672
#print axioms m6_j_78337
#print axioms m6_j_78832
#print axioms m6_j_80112
#print axioms m6_j_80577
#print axioms m6_j_81424
#print axioms m6_j_81856
#print axioms m6_j_83584
#print axioms m6_j_85312
#print axioms m6_j_89200
#print axioms m6_j_90001
#print axioms m6_j_90561
#print axioms m6_j_92224
#print axioms m6_j_97408
#print axioms m6_j_97777
#print axioms m6_j_99329
#print axioms m6_j_99568
#print axioms m6_j_100848
#print axioms m6_j_101616
#print axioms m6_j_102160
#print axioms m6_j_102756
#print axioms m6_j_104320
#print axioms m6_j_107760
#print axioms m6_j_115201
#print axioms m6_j_115984
#print axioms m6_j_117441
#print axioms m6_j_119286
#print axioms m6_j_121473
#print axioms m6_j_121600
#print axioms m6_j_124993
#print axioms m6_j_125056
#print axioms m6_j_127216
#print axioms m6_j_127233
#print axioms m6_j_130806
#print axioms m6_j_132336
#print axioms m6_j_137584
#print axioms m6_j_145398
#print axioms m6_j_147952
#print axioms m6_j_151408
#print axioms m6_j_156150
#print axioms m6_j_156912
#print axioms m6_j_158320
#print axioms m6_j_159985
#print axioms m6_j_161776
#print axioms m6_j_163056
#print axioms m6_j_166134
#print axioms m6_j_168688
#print axioms m6_j_169200
#print axioms m6_j_175344
#print axioms m6_j_175600
#print axioms m6_j_179056
#print axioms m6_j_182262
#print axioms m6_j_182512
#print axioms m6_j_188150
#print axioms m6_j_192016
#print axioms m6_j_193014
#print axioms m6_j_194550
#print axioms m6_j_198928
#print axioms m6_j_205840
#print axioms m6_j_208374
#print axioms m6_j_210160
#print axioms m6_j_212752
#print axioms m6_j_214417
#print axioms m6_j_219664
#print axioms m6_j_222193
#print axioms m6_j_223984
#print axioms m6_j_226576
#print axioms m6_j_226806
#print axioms m6_j_228342
#print axioms m6_j_234352
#print axioms m6_j_240630
#print axioms m6_j_242934
#print axioms m6_j_244470
#print axioms m6_j_244720
#print axioms m6_j_255222
#print axioms m6_j_269814
#print axioms m6_j_280080
#print axioms m6_j_280566
#print axioms m6_j_302608
#print axioms m6_j_317430
#print axioms m6_j_331254
#print axioms m6_j_332022
#print axioms m6_j_337168
#print axioms m6_j_342774
#print axioms m6_j_346609
#print axioms m6_j_371728
#print axioms m6_j_374262
#print axioms m6_j_379638
#print axioms m6_j_389622
#print axioms m6_j_394230
#print axioms m6_j_394998
#print axioms m6_j_404982
#print axioms m6_j_413200
#print axioms m6_j_413430
#print axioms m6_j_421110
#print axioms m6_j_427024
#print axioms m6_j_427254
#print axioms m6_j_429558
#print axioms m6_j_431094
#print axioms m6_j_435702
#print axioms m6_j_441846
#print axioms m6_j_447990
#print axioms m6_j_454672
#print axioms m6_j_456438
#print axioms m6_j_468496
#print axioms m6_j_485366
#print axioms m6_j_489232
#print axioms m6_j_503056
#print axioms m6_j_504054
#print axioms m6_j_506102

end Collatz.PrincipiaDescent
