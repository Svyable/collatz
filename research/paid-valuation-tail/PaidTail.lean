import Lean

/-! Arithmetic kernel checks for the paid high-valuation tail. -/
namespace CollatzPaidTail

def step (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3*n+1)/2

def iter : Nat → Nat → Nat
  | 0, n => n
  | k+1, n => iter k (step n)

/-- An affine arm is paid throughout the parameter ray if its intercept and slope are paid. -/
theorem paid_affine {w b d x s : Nat} (h₀ : w*x ≤ b) (h₁ : w*s ≤ d) (q : Nat) :
    w*(x+s*q) ≤ b+d*q := by
  simpa only [Nat.mul_add, Nat.mul_assoc] using
    Nat.add_le_add h₀ (Nat.mul_le_mul_right q h₁)

/-- When the first profile arm has valuation at least three, the second has valuation two. -/
theorem first_high_forces_second_val_two {x : Nat} (hx : 0 < x)
    (h : (3*x+1)%8=0) : (54*x-2)%8=4 := by
  omega

/-- Once an integer is explicitly a multiple of a power of two, these steps are pure halvings. -/
theorem halvings (r y : Nat) : iter r (2^r*y) = y := by
  induction r with
  | zero => simp [iter]
  | succ r ih =>
    have he : 2^(r+1)*y = (2^r*y)*2 := by
      rw [Nat.pow_succ]
      ac_rfl
    rw [iter, he, step, Nat.mul_mod_left, ite_eq_left rfl, Nat.mul_div_cancel _ (by decide)]
    exact ih

/-- Payment at an intermediate point needs divisibility, not an exact valuation. -/
theorem paid_tail {r x y B w : Nat} (hx : x%2 ≠ 0)
    (hy : 3*x+1 = 2^(r+1)*y) (hp : w*(3*x+1) ≤ 2^(r+1)*B) :
    iter (r+1) x = y ∧ w*y ≤ B := by
  constructor
  · have he : 2^(r+1)*y = (2^r*y)*2 := by
      rw [Nat.pow_succ]
      ac_rfl
    rw [iter, step, ite_eq_right hx, hy, he, Nat.mul_div_cancel _ (by decide)]
    exact halvings r y
  · rw [hy, Nat.mul_left_comm] at hp
    exact Nat.le_of_mul_le_mul_left hp (Nat.pow_pos (by decide))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Both forward endpoints and payments on the replay chart for parent 334954. -/
theorem seed_paid_arms (q : Nat) :
    iter 27 (167477+5570730176784211237046059008*q) = 1+30257271966902092038144*q ∧
    iter 90 (3014585+100273143182115802266829062144*q) = 1+26588814358957503287787*q ∧
    196609*(1+30257271966902092038144*q) ≤ 334954+11141460353568422474092118016*q ∧
    196609*(1+26588814358957503287787*q) ≤ 334954+11141460353568422474092118016*q := by
  have a0 : step (167477+5570730176784211237046059008*q) = 251216+8356095265176316855569088512*q := by
    unfold step
    split <;> omega
  have a1 : step (251216+8356095265176316855569088512*q) = 125608+4178047632588158427784544256*q := by
    unfold step
    split <;> omega
  have a2 : step (125608+4178047632588158427784544256*q) = 62804+2089023816294079213892272128*q := by
    unfold step
    split <;> omega
  have a3 : step (62804+2089023816294079213892272128*q) = 31402+1044511908147039606946136064*q := by
    unfold step
    split <;> omega
  have a4 : step (31402+1044511908147039606946136064*q) = 15701+522255954073519803473068032*q := by
    unfold step
    split <;> omega
  have a5 : step (15701+522255954073519803473068032*q) = 23552+783383931110279705209602048*q := by
    unfold step
    split <;> omega
  have a6 : step (23552+783383931110279705209602048*q) = 11776+391691965555139852604801024*q := by
    unfold step
    split <;> omega
  have a7 : step (11776+391691965555139852604801024*q) = 5888+195845982777569926302400512*q := by
    unfold step
    split <;> omega
  have a8 : step (5888+195845982777569926302400512*q) = 2944+97922991388784963151200256*q := by
    unfold step
    split <;> omega
  have a9 : step (2944+97922991388784963151200256*q) = 1472+48961495694392481575600128*q := by
    unfold step
    split <;> omega
  have a10 : step (1472+48961495694392481575600128*q) = 736+24480747847196240787800064*q := by
    unfold step
    split <;> omega
  have a11 : step (736+24480747847196240787800064*q) = 368+12240373923598120393900032*q := by
    unfold step
    split <;> omega
  have a12 : step (368+12240373923598120393900032*q) = 184+6120186961799060196950016*q := by
    unfold step
    split <;> omega
  have a13 : step (184+6120186961799060196950016*q) = 92+3060093480899530098475008*q := by
    unfold step
    split <;> omega
  have a14 : step (92+3060093480899530098475008*q) = 46+1530046740449765049237504*q := by
    unfold step
    split <;> omega
  have a15 : step (46+1530046740449765049237504*q) = 23+765023370224882524618752*q := by
    unfold step
    split <;> omega
  have a16 : step (23+765023370224882524618752*q) = 35+1147535055337323786928128*q := by
    unfold step
    split <;> omega
  have a17 : step (35+1147535055337323786928128*q) = 53+1721302583005985680392192*q := by
    unfold step
    split <;> omega
  have a18 : step (53+1721302583005985680392192*q) = 80+2581953874508978520588288*q := by
    unfold step
    split <;> omega
  have a19 : step (80+2581953874508978520588288*q) = 40+1290976937254489260294144*q := by
    unfold step
    split <;> omega
  have a20 : step (40+1290976937254489260294144*q) = 20+645488468627244630147072*q := by
    unfold step
    split <;> omega
  have a21 : step (20+645488468627244630147072*q) = 10+322744234313622315073536*q := by
    unfold step
    split <;> omega
  have a22 : step (10+322744234313622315073536*q) = 5+161372117156811157536768*q := by
    unfold step
    split <;> omega
  have a23 : step (5+161372117156811157536768*q) = 8+242058175735216736305152*q := by
    unfold step
    split <;> omega
  have a24 : step (8+242058175735216736305152*q) = 4+121029087867608368152576*q := by
    unfold step
    split <;> omega
  have a25 : step (4+121029087867608368152576*q) = 2+60514543933804184076288*q := by
    unfold step
    split <;> omega
  have a26 : step (2+60514543933804184076288*q) = 1+30257271966902092038144*q := by
    unfold step
    split <;> omega
  have b0 : step (3014585+100273143182115802266829062144*q) = 4521878+150409714773173703400243593216*q := by
    unfold step
    split <;> omega
  have b1 : step (4521878+150409714773173703400243593216*q) = 2260939+75204857386586851700121796608*q := by
    unfold step
    split <;> omega
  have b2 : step (2260939+75204857386586851700121796608*q) = 3391409+112807286079880277550182694912*q := by
    unfold step
    split <;> omega
  have b3 : step (3391409+112807286079880277550182694912*q) = 5087114+169210929119820416325274042368*q := by
    unfold step
    split <;> omega
  have b4 : step (5087114+169210929119820416325274042368*q) = 2543557+84605464559910208162637021184*q := by
    unfold step
    split <;> omega
  have b5 : step (2543557+84605464559910208162637021184*q) = 3815336+126908196839865312243955531776*q := by
    unfold step
    split <;> omega
  have b6 : step (3815336+126908196839865312243955531776*q) = 1907668+63454098419932656121977765888*q := by
    unfold step
    split <;> omega
  have b7 : step (1907668+63454098419932656121977765888*q) = 953834+31727049209966328060988882944*q := by
    unfold step
    split <;> omega
  have b8 : step (953834+31727049209966328060988882944*q) = 476917+15863524604983164030494441472*q := by
    unfold step
    split <;> omega
  have b9 : step (476917+15863524604983164030494441472*q) = 715376+23795286907474746045741662208*q := by
    unfold step
    split <;> omega
  have b10 : step (715376+23795286907474746045741662208*q) = 357688+11897643453737373022870831104*q := by
    unfold step
    split <;> omega
  have b11 : step (357688+11897643453737373022870831104*q) = 178844+5948821726868686511435415552*q := by
    unfold step
    split <;> omega
  have b12 : step (178844+5948821726868686511435415552*q) = 89422+2974410863434343255717707776*q := by
    unfold step
    split <;> omega
  have b13 : step (89422+2974410863434343255717707776*q) = 44711+1487205431717171627858853888*q := by
    unfold step
    split <;> omega
  have b14 : step (44711+1487205431717171627858853888*q) = 67067+2230808147575757441788280832*q := by
    unfold step
    split <;> omega
  have b15 : step (67067+2230808147575757441788280832*q) = 100601+3346212221363636162682421248*q := by
    unfold step
    split <;> omega
  have b16 : step (100601+3346212221363636162682421248*q) = 150902+5019318332045454244023631872*q := by
    unfold step
    split <;> omega
  have b17 : step (150902+5019318332045454244023631872*q) = 75451+2509659166022727122011815936*q := by
    unfold step
    split <;> omega
  have b18 : step (75451+2509659166022727122011815936*q) = 113177+3764488749034090683017723904*q := by
    unfold step
    split <;> omega
  have b19 : step (113177+3764488749034090683017723904*q) = 169766+5646733123551136024526585856*q := by
    unfold step
    split <;> omega
  have b20 : step (169766+5646733123551136024526585856*q) = 84883+2823366561775568012263292928*q := by
    unfold step
    split <;> omega
  have b21 : step (84883+2823366561775568012263292928*q) = 127325+4235049842663352018394939392*q := by
    unfold step
    split <;> omega
  have b22 : step (127325+4235049842663352018394939392*q) = 190988+6352574763995028027592409088*q := by
    unfold step
    split <;> omega
  have b23 : step (190988+6352574763995028027592409088*q) = 95494+3176287381997514013796204544*q := by
    unfold step
    split <;> omega
  have b24 : step (95494+3176287381997514013796204544*q) = 47747+1588143690998757006898102272*q := by
    unfold step
    split <;> omega
  have b25 : step (47747+1588143690998757006898102272*q) = 71621+2382215536498135510347153408*q := by
    unfold step
    split <;> omega
  have b26 : step (71621+2382215536498135510347153408*q) = 107432+3573323304747203265520730112*q := by
    unfold step
    split <;> omega
  have b27 : step (107432+3573323304747203265520730112*q) = 53716+1786661652373601632760365056*q := by
    unfold step
    split <;> omega
  have b28 : step (53716+1786661652373601632760365056*q) = 26858+893330826186800816380182528*q := by
    unfold step
    split <;> omega
  have b29 : step (26858+893330826186800816380182528*q) = 13429+446665413093400408190091264*q := by
    unfold step
    split <;> omega
  have b30 : step (13429+446665413093400408190091264*q) = 20144+669998119640100612285136896*q := by
    unfold step
    split <;> omega
  have b31 : step (20144+669998119640100612285136896*q) = 10072+334999059820050306142568448*q := by
    unfold step
    split <;> omega
  have b32 : step (10072+334999059820050306142568448*q) = 5036+167499529910025153071284224*q := by
    unfold step
    split <;> omega
  have b33 : step (5036+167499529910025153071284224*q) = 2518+83749764955012576535642112*q := by
    unfold step
    split <;> omega
  have b34 : step (2518+83749764955012576535642112*q) = 1259+41874882477506288267821056*q := by
    unfold step
    split <;> omega
  have b35 : step (1259+41874882477506288267821056*q) = 1889+62812323716259432401731584*q := by
    unfold step
    split <;> omega
  have b36 : step (1889+62812323716259432401731584*q) = 2834+94218485574389148602597376*q := by
    unfold step
    split <;> omega
  have b37 : step (2834+94218485574389148602597376*q) = 1417+47109242787194574301298688*q := by
    unfold step
    split <;> omega
  have b38 : step (1417+47109242787194574301298688*q) = 2126+70663864180791861451948032*q := by
    unfold step
    split <;> omega
  have b39 : step (2126+70663864180791861451948032*q) = 1063+35331932090395930725974016*q := by
    unfold step
    split <;> omega
  have b40 : step (1063+35331932090395930725974016*q) = 1595+52997898135593896088961024*q := by
    unfold step
    split <;> omega
  have b41 : step (1595+52997898135593896088961024*q) = 2393+79496847203390844133441536*q := by
    unfold step
    split <;> omega
  have b42 : step (2393+79496847203390844133441536*q) = 3590+119245270805086266200162304*q := by
    unfold step
    split <;> omega
  have b43 : step (3590+119245270805086266200162304*q) = 1795+59622635402543133100081152*q := by
    unfold step
    split <;> omega
  have b44 : step (1795+59622635402543133100081152*q) = 2693+89433953103814699650121728*q := by
    unfold step
    split <;> omega
  have b45 : step (2693+89433953103814699650121728*q) = 4040+134150929655722049475182592*q := by
    unfold step
    split <;> omega
  have b46 : step (4040+134150929655722049475182592*q) = 2020+67075464827861024737591296*q := by
    unfold step
    split <;> omega
  have b47 : step (2020+67075464827861024737591296*q) = 1010+33537732413930512368795648*q := by
    unfold step
    split <;> omega
  have b48 : step (1010+33537732413930512368795648*q) = 505+16768866206965256184397824*q := by
    unfold step
    split <;> omega
  have b49 : step (505+16768866206965256184397824*q) = 758+25153299310447884276596736*q := by
    unfold step
    split <;> omega
  have b50 : step (758+25153299310447884276596736*q) = 379+12576649655223942138298368*q := by
    unfold step
    split <;> omega
  have b51 : step (379+12576649655223942138298368*q) = 569+18864974482835913207447552*q := by
    unfold step
    split <;> omega
  have b52 : step (569+18864974482835913207447552*q) = 854+28297461724253869811171328*q := by
    unfold step
    split <;> omega
  have b53 : step (854+28297461724253869811171328*q) = 427+14148730862126934905585664*q := by
    unfold step
    split <;> omega
  have b54 : step (427+14148730862126934905585664*q) = 641+21223096293190402358378496*q := by
    unfold step
    split <;> omega
  have b55 : step (641+21223096293190402358378496*q) = 962+31834644439785603537567744*q := by
    unfold step
    split <;> omega
  have b56 : step (962+31834644439785603537567744*q) = 481+15917322219892801768783872*q := by
    unfold step
    split <;> omega
  have b57 : step (481+15917322219892801768783872*q) = 722+23875983329839202653175808*q := by
    unfold step
    split <;> omega
  have b58 : step (722+23875983329839202653175808*q) = 361+11937991664919601326587904*q := by
    unfold step
    split <;> omega
  have b59 : step (361+11937991664919601326587904*q) = 542+17906987497379401989881856*q := by
    unfold step
    split <;> omega
  have b60 : step (542+17906987497379401989881856*q) = 271+8953493748689700994940928*q := by
    unfold step
    split <;> omega
  have b61 : step (271+8953493748689700994940928*q) = 407+13430240623034551492411392*q := by
    unfold step
    split <;> omega
  have b62 : step (407+13430240623034551492411392*q) = 611+20145360934551827238617088*q := by
    unfold step
    split <;> omega
  have b63 : step (611+20145360934551827238617088*q) = 917+30218041401827740857925632*q := by
    unfold step
    split <;> omega
  have b64 : step (917+30218041401827740857925632*q) = 1376+45327062102741611286888448*q := by
    unfold step
    split <;> omega
  have b65 : step (1376+45327062102741611286888448*q) = 688+22663531051370805643444224*q := by
    unfold step
    split <;> omega
  have b66 : step (688+22663531051370805643444224*q) = 344+11331765525685402821722112*q := by
    unfold step
    split <;> omega
  have b67 : step (344+11331765525685402821722112*q) = 172+5665882762842701410861056*q := by
    unfold step
    split <;> omega
  have b68 : step (172+5665882762842701410861056*q) = 86+2832941381421350705430528*q := by
    unfold step
    split <;> omega
  have b69 : step (86+2832941381421350705430528*q) = 43+1416470690710675352715264*q := by
    unfold step
    split <;> omega
  have b70 : step (43+1416470690710675352715264*q) = 65+2124706036066013029072896*q := by
    unfold step
    split <;> omega
  have b71 : step (65+2124706036066013029072896*q) = 98+3187059054099019543609344*q := by
    unfold step
    split <;> omega
  have b72 : step (98+3187059054099019543609344*q) = 49+1593529527049509771804672*q := by
    unfold step
    split <;> omega
  have b73 : step (49+1593529527049509771804672*q) = 74+2390294290574264657707008*q := by
    unfold step
    split <;> omega
  have b74 : step (74+2390294290574264657707008*q) = 37+1195147145287132328853504*q := by
    unfold step
    split <;> omega
  have b75 : step (37+1195147145287132328853504*q) = 56+1792720717930698493280256*q := by
    unfold step
    split <;> omega
  have b76 : step (56+1792720717930698493280256*q) = 28+896360358965349246640128*q := by
    unfold step
    split <;> omega
  have b77 : step (28+896360358965349246640128*q) = 14+448180179482674623320064*q := by
    unfold step
    split <;> omega
  have b78 : step (14+448180179482674623320064*q) = 7+224090089741337311660032*q := by
    unfold step
    split <;> omega
  have b79 : step (7+224090089741337311660032*q) = 11+336135134612005967490048*q := by
    unfold step
    split <;> omega
  have b80 : step (11+336135134612005967490048*q) = 17+504202701918008951235072*q := by
    unfold step
    split <;> omega
  have b81 : step (17+504202701918008951235072*q) = 26+756304052877013426852608*q := by
    unfold step
    split <;> omega
  have b82 : step (26+756304052877013426852608*q) = 13+378152026438506713426304*q := by
    unfold step
    split <;> omega
  have b83 : step (13+378152026438506713426304*q) = 20+567228039657760070139456*q := by
    unfold step
    split <;> omega
  have b84 : step (20+567228039657760070139456*q) = 10+283614019828880035069728*q := by
    unfold step
    split <;> omega
  have b85 : step (10+283614019828880035069728*q) = 5+141807009914440017534864*q := by
    unfold step
    split <;> omega
  have b86 : step (5+141807009914440017534864*q) = 8+212710514871660026302296*q := by
    unfold step
    split <;> omega
  have b87 : step (8+212710514871660026302296*q) = 4+106355257435830013151148*q := by
    unfold step
    split <;> omega
  have b88 : step (4+106355257435830013151148*q) = 2+53177628717915006575574*q := by
    unfold step
    split <;> omega
  have b89 : step (2+53177628717915006575574*q) = 1+26588814358957503287787*q := by
    unfold step
    split <;> omega
  simp only [iter, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63, b64, b65, b66, b67, b68, b69, b70, b71, b72, b73, b74, b75, b76, b77, b78, b79, b80, b81, b82, b83, b84, b85, b86, b87, b88, b89]
  exact ⟨trivial, trivial, paid_affine (by decide) (by decide) q,
    paid_affine (by decide) (by decide) q⟩

#print axioms paid_affine
#print axioms first_high_forces_second_val_two
#print axioms paid_tail
#print axioms seed_paid_arms
end CollatzPaidTail
