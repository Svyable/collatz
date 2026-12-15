import Collatz.Engine

/-!
# Direct orbit certificates for the finite M1 survivor corpus

The parent column is pinned to the M1 survivor table at
Svyable/collatz commit 26000e885247be1926ac396c6451e427a43ed694.
Both physical profile arms reach 1. No paid comparison or sparse membership
hypothesis is used. The statement is finite, not a residue-class claim.
-/
namespace Collatz.M1Direct

structure Row where
  parent : ℕ
  leftClock : ℕ
  rightClock : ℕ

def check (r : Row) : Bool :=
  decide (collatzStep^[r.leftClock] r.parent = 1 ∧
    collatzStep^[r.rightClock] (9 * r.parent - 1) = 1)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def chunk00 : List Row := [
  ⟨3417706, 98, 106⟩,
  ⟨20006506, 110, 229⟩,
  ⟨24651370, 74, 150⟩,
  ⟨26420842, 139, 101⟩,
  ⟨28190314, 55, 147⟩,
  ⟨36595306, 92, 130⟩,
  ⟨45000298, 116, 219⟩,
  ⟨48539242, 62, 143⟩,
  ⟨52962922, 121, 129⟩,
  ⟨60040810, 80, 110⟩]

private theorem chunk00_ok : chunk00.all check = true := by decide

def chunk01 : List Row := [
  ⟨93955690, 68, 106⟩,
  ⟨110175850, 76, 214⟩,
  ⟨116000362, 138, 68⟩,
  ⟨132146794, 97, 97⟩,
  ⟨4537450, 89, 62⟩,
  ⟨13827178, 100, 73⟩,
  ⟨18250858, 75, 94⟩,
  ⟨25771114, 177, 139⟩,
  ⟨27540586, 147, 147⟩,
  ⟨35650666, 84, 122⟩]

private theorem chunk01_ok : chunk01.all check = true := by decide

def chunk02 : List Row := [
  ⟨39631978, 62, 184⟩,
  ⟨40369258, 76, 108⟩,
  ⟨54082666, 110, 167⟩,
  ⟨63372394, 72, 134⟩,
  ⟨65141866, 96, 96⟩,
  ⟨66026602, 96, 77⟩,
  ⟨73546858, 150, 123⟩,
  ⟨82394218, 90, 90⟩,
  ⟨85490794, 109, 147⟩,
  ⟨89914474, 79, 109⟩]

private theorem chunk02_ok : chunk02.all check = true := by decide

def chunk03 : List Row := [
  ⟨93453418, 52, 125⟩,
  ⟨94338154, 60, 247⟩,
  ⟨99351658, 68, 95⟩,
  ⟨104954986, 65, 187⟩,
  ⟨110705770, 122, 214⟩,
  ⟨112032874, 57, 122⟩,
  ⟨133266538, 127, 97⟩,
  ⟨135036010, 78, 135⟩,
  ⟨135920746, 97, 227⟩,
  ⟨161578090, 140, 205⟩]

private theorem chunk03_ok : chunk03.all check = true := by decide

def chunk04 : List Row := [
  ⟨181042282, 80, 145⟩,
  ⟨192986218, 69, 172⟩,
  ⟨206699626, 58, 161⟩,
  ⟨228818026, 196, 101⟩,
  ⟨233241706, 82, 158⟩,
  ⟨242531434, 63, 93⟩,
  ⟨243416170, 93, 109⟩,
  ⟨255360106, 71, 85⟩,
  ⟨268188778, 98, 117⟩,
  ⟨278363242, 144, 106⟩]

private theorem chunk04_ok : chunk04.all check = true := by decide

def chunk05 : List Row := [
  ⟨287652970, 82, 171⟩,
  ⟨4025962, 76, 176⟩,
  ⟨198667882, 61, 194⟩,
  ⟨2952298, 47, 74⟩,
  ⟨10914922, 133, 76⟩,
  ⟨18877546, 91, 110⟩,
  ⟨50728042, 105, 105⟩,
  ⟨66653290, 58, 96⟩,
  ⟨98503786, 76, 60⟩,
  ⟨130354282, 81, 127⟩]

private theorem chunk05_ok : chunk05.all check = true := by decide

def chunk06 : List Row := [
  ⟨138316906, 86, 162⟩,
  ⟨162204778, 110, 78⟩,
  ⟨178130026, 126, 126⟩,
  ⟨194055274, 64, 153⟩,
  ⟨225905770, 93, 93⟩,
  ⟨257756266, 82, 74⟩,
  ⟨297569386, 133, 133⟩,
  ⟨313494634, 149, 160⟩,
  ⟨321457258, 111, 122⟩,
  ⟨329419882, 92, 92⟩]

private theorem chunk06_ok : chunk06.all check = true := by decide

def chunk07 : List Row := [
  ⟨353307754, 222, 119⟩,
  ⟨377195626, 211, 108⟩,
  ⟨385158250, 116, 108⟩,
  ⟨393120874, 135, 154⟩,
  ⟨424971370, 100, 105⟩,
  ⟨448859242, 113, 197⟩,
  ⟨480709738, 83, 224⟩,
  ⟨560335978, 191, 72⟩,
  ⟨576261226, 83, 83⟩,
  ⟨11214442, 76, 76⟩]

private theorem chunk07_ok : chunk07.all check = true := by decide

def chunk08 : List Row := [
  ⟨12983914, 157, 157⟩,
  ⟨35102314, 84, 103⟩,
  ⟨43064938, 89, 165⟩,
  ⟨64298602, 126, 172⟩,
  ⟨84647530, 128, 128⟩,
  ⟨217652842, 93, 131⟩,
  ⟨227974762, 74, 196⟩,
  ⟨246554218, 74, 185⟩,
  ⟨289316458, 152, 171⟩,
  ⟨297868906, 141, 141⟩]

private theorem chunk08_ok : chunk08.all check = true := by decide

def chunk09 : List Row := [
  ⟨315858538, 149, 117⟩,
  ⟨326180458, 141, 141⟩,
  ⟨360980074, 81, 146⟩,
  ⟨371301994, 81, 184⟩,
  ⟨417308266, 105, 170⟩,
  ⟨457711210, 59, 159⟩,
  ⟨530849386, 175, 145⟩,
  ⟨541171306, 94, 221⟩,
  ⟨559750762, 121, 145⟩,
  ⟨575970922, 99, 183⟩]

private theorem chunk09_ok : chunk09.all check = true := by decide

def chunk10 : List Row := [
  ⟨586292842, 134, 88⟩,
  ⟨36498538, 76, 149⟩,
  ⟨60681322, 99, 159⟩,
  ⟨76606570, 131, 74⟩,
  ⟨140307562, 51, 105⟩,
  ⟨179825770, 53, 183⟩,
  ⟨188083306, 126, 107⟩,
  ⟨204008554, 115, 245⟩,
  ⟨235859050, 120, 93⟩,
  ⟨283634794, 87, 171⟩]

private theorem chunk10_ok : chunk10.all check = true := by decide

def chunk11 : List Row := [
  ⟨315485290, 49, 103⟩,
  ⟨323153002, 57, 95⟩,
  ⟨331410538, 73, 111⟩,
  ⟨349695082, 73, 176⟩,
  ⟨363261034, 138, 160⟩,
  ⟨369159274, 127, 230⟩,
  ⟨411036778, 73, 170⟩,
  ⟨458812522, 75, 102⟩,
  ⟨464710762, 121, 94⟩,
  ⟨468249706, 140, 140⟩]

private theorem chunk11_ok : chunk11.all check = true := by decide

def chunk12 : List Row := [
  ⟨496561258, 148, 194⟩,
  ⟨586214506, 69, 88⟩,
  ⟨609807466, 58, 115⟩,
  ⟨633990250, 104, 161⟩,
  ⟨681765994, 131, 261⟩,
  ⟨697691242, 139, 85⟩,
  ⟨723053674, 93, 112⟩,
  ⟨729541738, 63, 166⟩,
  ⟨745466986, 71, 101⟩,
  ⟨751365226, 139, 109⟩]

private theorem chunk12_ok : chunk12.all check = true := by decide

def chunk13 : List Row := [
  ⟨777317482, 66, 82⟩,
  ⟨779676778, 82, 163⟩,
  ⟨807988330, 136, 144⟩,
  ⟨809167978, 182, 128⟩,
  ⟨825093226, 87, 247⟩,
  ⟨841018474, 136, 125⟩,
  ⟨968420458, 95, 187⟩,
  ⟨1032121450, 92, 214⟩,
  ⟨1079897194, 95, 184⟩,
  ⟨1127672938, 108, 122⟩]

private theorem chunk13_ok : chunk13.all check = true := by decide

def chunk14 : List Row := [
  ⟨151016554, 151, 151⟩,
  ⟨414727786, 135, 135⟩,
  ⟨988036714, 149, 157⟩,
  ⟨24849514, 58, 150⟩,
  ⟨56700010, 148, 170⟩,
  ⟨143993962, 97, 170⟩,
  ⟨215952490, 96, 164⟩,
  ⟨375204970, 108, 108⟩,
  ⟨470756458, 121, 197⟩,
  ⟨534457450, 118, 145⟩]

private theorem chunk14_ok : chunk14.all check = true := by decide

def chunk15 : List Row := [
  ⟨884812906, 79, 171⟩,
  ⟨916663402, 152, 125⟩,
  ⟨948513898, 133, 206⟩,
  ⟨980364394, 92, 233⟩,
  ⟨1012214890, 138, 138⟩,
  ⟨1044065386, 157, 165⟩,
  ⟨1290611818, 151, 189⟩,
  ⟨1394420842, 94, 281⟩,
  ⟨1553673322, 156, 175⟩,
  ⟨1712925802, 115, 172⟩]

private theorem chunk15_ok : chunk15.all check = true := by decide

def chunk16 : List Row := [
  ⟨1904028778, 115, 153⟩,
  ⟨1967729770, 234, 142⟩,
  ⟨2095131754, 166, 204⟩,
  ⟨2158832746, 128, 150⟩,
  ⟨2254384234, 109, 204⟩,
  ⟨2318085226, 212, 193⟩,
  ⟨473502826, 205, 205⟩,
  ⟨4675690, 100, 192⟩,
  ⟨29448298, 109, 98⟩,
  ⟨32987242, 76, 171⟩]

private theorem chunk16_ok : chunk16.all check = true := by decide

def chunk17 : List Row := [
  ⟨36526186, 49, 92⟩,
  ⟨38885482, 92, 92⟩,
  ⟨75454570, 93, 177⟩,
  ⟨146233450, 151, 62⟩,
  ⟨248862826, 128, 123⟩,
  ⟨259479658, 155, 155⟩,
  ⟨316102762, 84, 179⟩,
  ⟨344414314, 157, 138⟩,
  ⟨549673066, 164, 156⟩,
  ⟨602757226, 77, 96⟩]

private theorem chunk17_ok : chunk17.all check = true := by decide

def chunk18 : List Row := [
  ⟨669997162, 131, 196⟩,
  ⟨719542378, 82, 96⟩,
  ⟨765548650, 101, 193⟩,
  ⟨839866474, 190, 98⟩,
  ⟨866998378, 98, 190⟩,
  ⟨889411690, 152, 152⟩,
  ⟨896489578, 95, 217⟩,
  ⟨960190570, 84, 187⟩,
  ⟨1045125226, 119, 130⟩,
  ⟨1052203114, 138, 138⟩]

private theorem chunk18_ok : chunk18.all check = true := by decide

def chunk19 : List Row := [
  ⟨1108826218, 119, 92⟩,
  ⟨1119443050, 146, 146⟩,
  ⟨1126520938, 135, 138⟩,
  ⟨1176066154, 100, 192⟩,
  ⟨1243306090, 181, 162⟩,
  ⟨1292851306, 81, 227⟩,
  ⟨1462720618, 94, 148⟩,
  ⟨1526421610, 102, 194⟩,
  ⟨1529960554, 91, 121⟩,
  ⟨1579505770, 137, 186⟩]

private theorem chunk19_ok : chunk19.all check = true := by decide

def chunk20 : List Row := [
  ⟨1724602474, 83, 99⟩,
  ⟨1749375082, 96, 115⟩,
  ⟨1795381354, 126, 110⟩,
  ⟨1816615018, 153, 199⟩,
  ⟨1820153962, 91, 180⟩,
  ⟨1866160234, 53, 161⟩,
  ⟨1905088618, 180, 253⟩,
  ⟨1940478058, 169, 169⟩,
  ⟨1968789610, 131, 234⟩,
  ⟨1979406442, 93, 131⟩]

private theorem chunk20_ok : chunk20.all check = true := by decide

def chunk21 : List Row := [
  ⟨1986484330, 77, 169⟩,
  ⟨2007717994, 112, 131⟩,
  ⟨2036029546, 120, 96⟩,
  ⟨2064341098, 74, 177⟩,
  ⟨2103269482, 223, 223⟩,
  ⟨2236569706, 185, 101⟩,
  ⟨2322684010, 71, 277⟩,
  ⟨2332121194, 101, 182⟩,
  ⟨450559594, 132, 132⟩,
  ⟨737214058, 166, 231⟩]

private theorem chunk21_ok : chunk21.all check = true := by decide

def chunk22 : List Row := [
  ⟨1023868522, 122, 138⟩,
  ⟨1597177450, 167, 202⟩]

private theorem chunk22_ok : chunk22.all check = true := by decide

def rows : List Row :=
  chunk00 ++ chunk01 ++ chunk02 ++ chunk03 ++ chunk04 ++ chunk05 ++ chunk06 ++ chunk07 ++ chunk08 ++ chunk09 ++ chunk10 ++ chunk11 ++ chunk12 ++ chunk13 ++ chunk14 ++ chunk15 ++ chunk16 ++ chunk17 ++ chunk18 ++ chunk19 ++ chunk20 ++ chunk21 ++ chunk22

theorem all_rows_checked : rows.all check = true := by
  simp [rows, List.all_append,
    chunk00_ok, chunk01_ok, chunk02_ok, chunk03_ok, chunk04_ok, chunk05_ok, chunk06_ok, chunk07_ok, chunk08_ok, chunk09_ok, chunk10_ok, chunk11_ok, chunk12_ok, chunk13_ok, chunk14_ok, chunk15_ok, chunk16_ok, chunk17_ok, chunk18_ok, chunk19_ok, chunk20_ok, chunk21_ok, chunk22_ok]

theorem reachesOne_both {r : Row} (hr : r ∈ rows) :
    reachesOne r.parent ∧ reachesOne (9 * r.parent - 1) := by
  have hc : check r = true := List.all_eq_true.mp all_rows_checked r hr
  have hs : collatzStep^[r.leftClock] r.parent = 1 ∧
      collatzStep^[r.rightClock] (9 * r.parent - 1) = 1 :=
    of_decide_eq_true hc
  exact ⟨⟨r.leftClock, hs.1⟩, ⟨r.rightClock, hs.2⟩⟩

private theorem label_iter {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n)) :
    ∀ k n, P n ↔ P (collatzStep^[k] n)
  | 0, _ => Iff.rfl
  | k + 1, n => by
    rw [Function.iterate_succ_apply]
    exact (hp n).trans (label_iter hp k _)

/-- The physical profile comparison for any listed row, with no paid gate. -/
theorem profile_of_mem {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    {r : Row} (hr : r ∈ rows) : P r.parent ↔ P (9 * r.parent - 1) := by
  rcases reachesOne_both hr with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  have hl := label_iter hp i r.parent
  have hR := label_iter hp j (9 * r.parent - 1)
  rw [hi] at hl
  rw [hj] at hR
  exact hl.trans hR.symm

end Collatz.M1Direct

#print axioms Collatz.M1Direct.all_rows_checked
#print axioms Collatz.M1Direct.reachesOne_both
#print axioms Collatz.M1Direct.profile_of_mem
