import Collatz.PrincipiaPath

/-! Machine-checked routes discovered by ascending sparse graph search.
Each certificate checks exact orbit meetings and strict gate order.
Actual sparse membership is a separate hypothesis, with request witnesses
in research/principia-paid-paths.json. No global termination assumed. -/
namespace Collatz.PrincipiaPath.Examples

def cert_1643338 : Certificate := ⟨1643338, [1316170], [
    .meet 1316170 17 4,
    .up 1316170,
    .meet 14790041 13 26]⟩

theorem cert_1643338_ok : cert_1643338.check = true := by decide +kernel

def cert_2376586 : Certificate := ⟨2376586, [1306, 59482], [
    .meet 1306 44 14,
    .up 1306,
    .meet 59482 18 14,
    .up 59482,
    .meet 21389273 0 18]⟩

theorem cert_2376586_ok : cert_2376586.check = true := by decide +kernel

def cert_2823706 : Certificate := ⟨2823706, [7354, 52714, 65818, 1306, 1908154], [
    .meet 66185 28 21,
    .down 7354,
    .meet 52714 14 20,
    .up 52714,
    .meet 592361 3 16,
    .down 65818,
    .meet 1306 16 4,
    .up 1306,
    .meet 1908154 25 26,
    .up 1908154,
    .meet 25413353 0 18]⟩

theorem cert_2823706_ok : cert_2823706.check = true := by decide +kernel

def cert_4379194 : Certificate := ⟨4379194, [3117610], [
    .meet 3117610 18 8,
    .up 3117610,
    .meet 39412745 0 10]⟩

theorem cert_4379194_ok : cert_4379194.check = true := by decide +kernel

def cert_7555546 : Certificate := ⟨7555546, [159562, 3610, 2795194], [
    .meet 159562 27 4,
    .up 159562,
    .meet 32489 44 37,
    .down 3610,
    .meet 2795194 17 25,
    .up 2795194,
    .meet 67999913 16 0]⟩

theorem cert_7555546_ok : cert_7555546.check = true := by decide +kernel

def cert_8453530 : Certificate := ⟨8453530, [28954, 3610, 1306], [
    .meet 260585 18 32,
    .down 28954,
    .meet 3610 12 9,
    .up 3610,
    .meet 1306 41 14,
    .up 1306,
    .meet 76081769 5 24]⟩

theorem cert_8453530_ok : cert_8453530.check = true := by decide +kernel

def cert_9097786 : Certificate := ⟨9097786, [6476842], [
    .meet 6476842 18 8,
    .up 6476842,
    .meet 81880073 0 10]⟩

theorem cert_9097786_ok : cert_9097786.check = true := by decide +kernel

def cert_9444682 : Certificate := ⟨9444682, [7083514], [
    .meet 7083514 6 4,
    .up 7083514,
    .meet 85002137 13 15]⟩

theorem cert_9444682_ok : cert_9444682.check = true := by decide +kernel

def cert_11084122 : Certificate := ⟨11084122, [52714, 65818, 153946], [
    .meet 52714 48 26,
    .up 52714,
    .meet 592361 3 16,
    .down 65818,
    .meet 153946 26 48,
    .up 153946,
    .meet 99757097 14 17]⟩

theorem cert_11084122_ok : cert_11084122.check = true := by decide +kernel

def cert_12905578 : Certificate := ⟨12905578, [1209898], [
    .meet 1209898 5 0,
    .up 1209898,
    .meet 116150201 11 16]⟩

theorem cert_12905578_ok : cert_12905578.check = true := by decide +kernel

def cert_13482010 : Certificate := ⟨13482010, [3791818, 1349722, 11375434], [
    .meet 3791818 9 4,
    .up 3791818,
    .meet 1349722 16 5,
    .up 1349722,
    .meet 102378905 3 14,
    .down 11375434,
    .meet 121338089 12 17]⟩

theorem cert_13482010_ok : cert_13482010.check = true := by decide +kernel

def cert_14168746 : Certificate := ⟨14168746, [97066, 11674, 5673898], [
    .meet 873593 15 30,
    .down 97066,
    .meet 11674 17 22,
    .up 11674,
    .meet 5673898 21 22,
    .up 5673898,
    .meet 127518713 3 17]⟩

theorem cert_14168746_ok : cert_14168746.check = true := by decide +kernel

def cert_14553658 : Certificate := ⟨14553658, [118810, 126874, 10360954], [
    .meet 118810 67 22,
    .up 118810,
    .meet 1141865 11 0,
    .down 126874,
    .meet 10360954 29 29,
    .up 10360954,
    .meet 130982921 0 10]⟩

theorem cert_14553658_ok : cert_14553658.check = true := by decide +kernel

def cert_14751082 : Certificate := ⟨14751082, [7001002], [
    .meet 7001002 21 12,
    .up 7001002,
    .meet 132759737 0 9]⟩

theorem cert_14751082_ok : cert_14751082.check = true := by decide +kernel

def cert_14914378 : Certificate := ⟨14914378, [9942922, 154, 1769626], [
    .meet 89486297 11 12,
    .down 9942922,
    .meet 154 35 0,
    .up 154,
    .meet 1769626 17 40,
    .up 1769626,
    .meet 134229401 3 14]⟩

theorem cert_14914378_ok : cert_14914378.check = true := by decide +kernel

def cert_15241978 : Certificate := ⟨15241978, [14467978], [
    .meet 14467978 12 4,
    .up 14467978,
    .meet 137177801 10 18]⟩

theorem cert_15241978_ok : cert_15241978.check = true := by decide +kernel

def cert_15638122 : Certificate := ⟨15638122, [1466074], [
    .meet 1466074 5 0,
    .up 1466074,
    .meet 140743097 10 15]⟩

theorem cert_15638122_ok : cert_15638122.check = true := by decide +kernel

def cert_16175674 : Certificate := ⟨16175674, [11515690], [
    .meet 11515690 18 8,
    .up 11515690,
    .meet 145581065 0 10]⟩

theorem cert_16175674_ok : cert_16175674.check = true := by decide +kernel

def cert_16378570 : Certificate := ⟨16378570, [118810, 126874, 614890], [
    .meet 118810 64 22,
    .up 118810,
    .meet 1141865 11 0,
    .down 126874,
    .meet 614890 29 17,
    .up 614890,
    .meet 147407129 3 22]⟩

theorem cert_16378570_ok : cert_16378570.check = true := by decide +kernel

def cert_16634314 : Certificate := ⟨16634314, [5192362, 65818, 52714, 4440826], [
    .meet 46731257 7 18,
    .down 5192362,
    .meet 65818 61 26,
    .up 65818,
    .meet 474425 16 3,
    .down 52714,
    .meet 4440826 37 37,
    .up 4440826,
    .meet 149708825 0 13]⟩

theorem cert_16634314_ok : cert_16634314.check = true := by decide +kernel

def cert_17655418 : Certificate := ⟨17655418, [15693706, 298, 2356714], [
    .meet 141243353 9 12,
    .down 15693706,
    .meet 2681 25 22,
    .down 298,
    .meet 2356714 4 36,
    .up 2356714,
    .meet 158898761 0 14]⟩

theorem cert_17655418_ok : cert_17655418.check = true := by decide +kernel

def cert_18534970 : Certificate := ⟨18534970, [13195306], [
    .meet 13195306 18 8,
    .up 13195306,
    .meet 166814729 0 10]⟩

theorem cert_18534970_ok : cert_18534970.check = true := by decide +kernel

def cert_19917514 : Certificate := ⟨19917514, [4201354, 6302026], [
    .meet 4201354 11 4,
    .up 4201354,
    .meet 6302026 13 12,
    .up 6302026,
    .meet 179257625 3 11]⟩

theorem cert_19917514_ok : cert_19917514.check = true := by decide +kernel

def certificates : List Certificate := [cert_1643338, cert_2376586, cert_2823706, cert_4379194, cert_7555546, cert_8453530, cert_9097786, cert_9444682, cert_11084122, cert_12905578, cert_13482010, cert_14168746, cert_14553658, cert_14751082, cert_14914378, cert_15241978, cert_15638122, cert_16175674, cert_16378570, cert_16634314, cert_17655418, cert_18534970, cert_19917514]

theorem certificates_checked : ∀ c ∈ certificates, c.check = true := by
  intro c hc
  simp only [certificates, List.mem_cons, List.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

end Collatz.PrincipiaPath.Examples

#print axioms Collatz.PrincipiaPath.Examples.certificates_checked
