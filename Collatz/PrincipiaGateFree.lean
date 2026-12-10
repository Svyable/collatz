import Collatz.PrincipiaAdjacent

/-! Direct affine coalescence for the original profile endpoints on
k = 22+32j. Unlike adjacent transport, these certificates require no
smaller-parent comparison and hence no sparse membership transfer.
Candidate proofs, pending CI. No claim of strict Residual11 shrink. -/

namespace Collatz.PrincipiaGateFree
open Collatz.PrincipiaAdjacent

private theorem iterStep {n x y z : ℕ}
    (h : collatzStep x = y) (h' : collatzStep^[n] y = z) :
    collatzStep^[n + 1] x = z := by
  rw [Function.iterate_succ_apply, h, h']

private theorem label {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    {n x y : ℕ} (h : collatzStep^[n] x = y) : P x ↔ P y := by
  subst y
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (hp x).trans ih

theorem ray_1203_2048_left (t : ℕ) :
    collatzStep^[20] (5546602 + 9437184 * t) = 34706 + 59049 * t :=
    iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (5546602 + 9437184 * t) = 2773301 + 4718592 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2773301 + 4718592 * t) = 4159952 + 7077888 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (4159952 + 7077888 * t) = 2079976 + 3538944 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2079976 + 3538944 * t) = 1039988 + 1769472 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1039988 + 1769472 * t) = 519994 + 884736 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (519994 + 884736 * t) = 259997 + 442368 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (259997 + 442368 * t) = 389996 + 663552 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (389996 + 663552 * t) = 194998 + 331776 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (194998 + 331776 * t) = 97499 + 165888 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (97499 + 165888 * t) = 146249 + 248832 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (146249 + 248832 * t) = 219374 + 373248 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (219374 + 373248 * t) = 109687 + 186624 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (109687 + 186624 * t) = 164531 + 279936 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (164531 + 279936 * t) = 246797 + 419904 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (246797 + 419904 * t) = 370196 + 629856 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (370196 + 629856 * t) = 185098 + 314928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (185098 + 314928 * t) = 92549 + 157464 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (92549 + 157464 * t) = 138824 + 236196 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (138824 + 236196 * t) = 69412 + 118098 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (69412 + 118098 * t) = 34706 + 59049 * t) (rfl))))))))))))))))))))

theorem ray_1203_2048_right (t : ℕ) :
    collatzStep^[20] (49919417 + 84934656 * t) = 34706 + 59049 * t :=
    iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (49919417 + 84934656 * t) = 74879126 + 127401984 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (74879126 + 127401984 * t) = 37439563 + 63700992 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (37439563 + 63700992 * t) = 56159345 + 95551488 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (56159345 + 95551488 * t) = 84239018 + 143327232 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (84239018 + 143327232 * t) = 42119509 + 71663616 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (42119509 + 71663616 * t) = 63179264 + 107495424 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (63179264 + 107495424 * t) = 31589632 + 53747712 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (31589632 + 53747712 * t) = 15794816 + 26873856 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (15794816 + 26873856 * t) = 7897408 + 13436928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (7897408 + 13436928 * t) = 3948704 + 6718464 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (3948704 + 6718464 * t) = 1974352 + 3359232 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1974352 + 3359232 * t) = 987176 + 1679616 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (987176 + 1679616 * t) = 493588 + 839808 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (493588 + 839808 * t) = 246794 + 419904 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (246794 + 419904 * t) = 123397 + 209952 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (123397 + 209952 * t) = 185096 + 314928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (185096 + 314928 * t) = 92548 + 157464 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (92548 + 157464 * t) = 46274 + 78732 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (46274 + 78732 * t) = 23137 + 39366 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (23137 + 39366 * t) = 34706 + 59049 * t) (rfl))))))))))))))))))))

theorem ray_1203_2048 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Profile P (22 + 32 * (1203 + 2048 * t)) := by
  unfold Profile
  rw [show 10 + 144 * (22 + 32 * (1203 + 2048 * t)) = 5546602 + 9437184 * t by omega,
      show 89 + 1296 * (22 + 32 * (1203 + 2048 * t)) = 49919417 + 84934656 * t by omega]
  exact (label hp (ray_1203_2048_left t)).trans (label hp (ray_1203_2048_right t)).symm

theorem ray_1095_2048_left (t : ℕ) :
    collatzStep^[20] (5048938 + 9437184 * t) = 31592 + 59049 * t :=
    iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (5048938 + 9437184 * t) = 2524469 + 4718592 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2524469 + 4718592 * t) = 3786704 + 7077888 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (3786704 + 7077888 * t) = 1893352 + 3538944 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1893352 + 3538944 * t) = 946676 + 1769472 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (946676 + 1769472 * t) = 473338 + 884736 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (473338 + 884736 * t) = 236669 + 442368 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (236669 + 442368 * t) = 355004 + 663552 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (355004 + 663552 * t) = 177502 + 331776 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (177502 + 331776 * t) = 88751 + 165888 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (88751 + 165888 * t) = 133127 + 248832 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (133127 + 248832 * t) = 199691 + 373248 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (199691 + 373248 * t) = 299537 + 559872 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (299537 + 559872 * t) = 449306 + 839808 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (449306 + 839808 * t) = 224653 + 419904 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (224653 + 419904 * t) = 336980 + 629856 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (336980 + 629856 * t) = 168490 + 314928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (168490 + 314928 * t) = 84245 + 157464 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (84245 + 157464 * t) = 126368 + 236196 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (126368 + 236196 * t) = 63184 + 118098 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (63184 + 118098 * t) = 31592 + 59049 * t) (rfl))))))))))))))))))))

theorem ray_1095_2048_right (t : ℕ) :
    collatzStep^[20] (45440441 + 84934656 * t) = 31592 + 59049 * t :=
    iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (45440441 + 84934656 * t) = 68160662 + 127401984 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (68160662 + 127401984 * t) = 34080331 + 63700992 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (34080331 + 63700992 * t) = 51120497 + 95551488 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (51120497 + 95551488 * t) = 76680746 + 143327232 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (76680746 + 143327232 * t) = 38340373 + 71663616 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (38340373 + 71663616 * t) = 57510560 + 107495424 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (57510560 + 107495424 * t) = 28755280 + 53747712 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (28755280 + 53747712 * t) = 14377640 + 26873856 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (14377640 + 26873856 * t) = 7188820 + 13436928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (7188820 + 13436928 * t) = 3594410 + 6718464 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (3594410 + 6718464 * t) = 1797205 + 3359232 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1797205 + 3359232 * t) = 2695808 + 5038848 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2695808 + 5038848 * t) = 1347904 + 2519424 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1347904 + 2519424 * t) = 673952 + 1259712 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (673952 + 1259712 * t) = 336976 + 629856 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (336976 + 629856 * t) = 168488 + 314928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (168488 + 314928 * t) = 84244 + 157464 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (84244 + 157464 * t) = 42122 + 78732 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (42122 + 78732 * t) = 21061 + 39366 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (21061 + 39366 * t) = 31592 + 59049 * t) (rfl))))))))))))))))))))

theorem ray_1095_2048 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Profile P (22 + 32 * (1095 + 2048 * t)) := by
  unfold Profile
  rw [show 10 + 144 * (22 + 32 * (1095 + 2048 * t)) = 5048938 + 9437184 * t by omega,
      show 89 + 1296 * (22 + 32 * (1095 + 2048 * t)) = 45440441 + 84934656 * t by omega]
  exact (label hp (ray_1095_2048_left t)).trans (label hp (ray_1095_2048_right t)).symm

theorem ray_2579_4096_left (t : ℕ) :
    collatzStep^[21] (11887210 + 18874368 * t) = 37190 + 59049 * t :=
    iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (11887210 + 18874368 * t) = 5943605 + 9437184 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (5943605 + 9437184 * t) = 8915408 + 14155776 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (8915408 + 14155776 * t) = 4457704 + 7077888 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (4457704 + 7077888 * t) = 2228852 + 3538944 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2228852 + 3538944 * t) = 1114426 + 1769472 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1114426 + 1769472 * t) = 557213 + 884736 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (557213 + 884736 * t) = 835820 + 1327104 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (835820 + 1327104 * t) = 417910 + 663552 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (417910 + 663552 * t) = 208955 + 331776 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (208955 + 331776 * t) = 313433 + 497664 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (313433 + 497664 * t) = 470150 + 746496 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (470150 + 746496 * t) = 235075 + 373248 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (235075 + 373248 * t) = 352613 + 559872 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (352613 + 559872 * t) = 528920 + 839808 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (528920 + 839808 * t) = 264460 + 419904 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (264460 + 419904 * t) = 132230 + 209952 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (132230 + 209952 * t) = 66115 + 104976 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (66115 + 104976 * t) = 99173 + 157464 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (99173 + 157464 * t) = 148760 + 236196 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (148760 + 236196 * t) = 74380 + 118098 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (74380 + 118098 * t) = 37190 + 59049 * t) (rfl)))))))))))))))))))))

theorem ray_2579_4096_right (t : ℕ) :
    collatzStep^[21] (106984889 + 169869312 * t) = 37190 + 59049 * t :=
    iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (106984889 + 169869312 * t) = 160477334 + 254803968 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (160477334 + 254803968 * t) = 80238667 + 127401984 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (80238667 + 127401984 * t) = 120358001 + 191102976 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (120358001 + 191102976 * t) = 180537002 + 286654464 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (180537002 + 286654464 * t) = 90268501 + 143327232 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (90268501 + 143327232 * t) = 135402752 + 214990848 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (135402752 + 214990848 * t) = 67701376 + 107495424 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (67701376 + 107495424 * t) = 33850688 + 53747712 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (33850688 + 53747712 * t) = 16925344 + 26873856 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (16925344 + 26873856 * t) = 8462672 + 13436928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (8462672 + 13436928 * t) = 4231336 + 6718464 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (4231336 + 6718464 * t) = 2115668 + 3359232 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2115668 + 3359232 * t) = 1057834 + 1679616 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1057834 + 1679616 * t) = 528917 + 839808 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (528917 + 839808 * t) = 793376 + 1259712 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (793376 + 1259712 * t) = 396688 + 629856 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (396688 + 629856 * t) = 198344 + 314928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (198344 + 314928 * t) = 99172 + 157464 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (99172 + 157464 * t) = 49586 + 78732 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (49586 + 78732 * t) = 24793 + 39366 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (24793 + 39366 * t) = 37190 + 59049 * t) (rfl)))))))))))))))))))))

theorem ray_2579_4096 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Profile P (22 + 32 * (2579 + 4096 * t)) := by
  unfold Profile
  rw [show 10 + 144 * (22 + 32 * (2579 + 4096 * t)) = 11887210 + 18874368 * t by omega,
      show 89 + 1296 * (22 + 32 * (2579 + 4096 * t)) = 106984889 + 169869312 * t by omega]
  exact (label hp (ray_2579_4096_left t)).trans (label hp (ray_2579_4096_right t)).symm

theorem ray_3763_4096_left (t : ℕ) :
    collatzStep^[21] (17343082 + 18874368 * t) = 162776 + 177147 * t :=
    iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (17343082 + 18874368 * t) = 8671541 + 9437184 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (8671541 + 9437184 * t) = 13007312 + 14155776 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (13007312 + 14155776 * t) = 6503656 + 7077888 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (6503656 + 7077888 * t) = 3251828 + 3538944 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (3251828 + 3538944 * t) = 1625914 + 1769472 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1625914 + 1769472 * t) = 812957 + 884736 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (812957 + 884736 * t) = 1219436 + 1327104 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1219436 + 1327104 * t) = 609718 + 663552 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (609718 + 663552 * t) = 304859 + 331776 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (304859 + 331776 * t) = 457289 + 497664 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (457289 + 497664 * t) = 685934 + 746496 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (685934 + 746496 * t) = 342967 + 373248 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (342967 + 373248 * t) = 514451 + 559872 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (514451 + 559872 * t) = 771677 + 839808 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (771677 + 839808 * t) = 1157516 + 1259712 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1157516 + 1259712 * t) = 578758 + 629856 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (578758 + 629856 * t) = 289379 + 314928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (289379 + 314928 * t) = 434069 + 472392 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (434069 + 472392 * t) = 651104 + 708588 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (651104 + 708588 * t) = 325552 + 354294 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (325552 + 354294 * t) = 162776 + 177147 * t) (rfl)))))))))))))))))))))

theorem ray_3763_4096_right (t : ℕ) :
    collatzStep^[21] (156087737 + 169869312 * t) = 162776 + 177147 * t :=
    iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (156087737 + 169869312 * t) = 234131606 + 254803968 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (234131606 + 254803968 * t) = 117065803 + 127401984 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (117065803 + 127401984 * t) = 175598705 + 191102976 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (175598705 + 191102976 * t) = 263398058 + 286654464 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (263398058 + 286654464 * t) = 131699029 + 143327232 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (131699029 + 143327232 * t) = 197548544 + 214990848 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (197548544 + 214990848 * t) = 98774272 + 107495424 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (98774272 + 107495424 * t) = 49387136 + 53747712 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (49387136 + 53747712 * t) = 24693568 + 26873856 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (24693568 + 26873856 * t) = 12346784 + 13436928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (12346784 + 13436928 * t) = 6173392 + 6718464 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (6173392 + 6718464 * t) = 3086696 + 3359232 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (3086696 + 3359232 * t) = 1543348 + 1679616 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1543348 + 1679616 * t) = 771674 + 839808 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (771674 + 839808 * t) = 385837 + 419904 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (385837 + 419904 * t) = 578756 + 629856 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (578756 + 629856 * t) = 289378 + 314928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (289378 + 314928 * t) = 144689 + 157464 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (144689 + 157464 * t) = 217034 + 236196 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (217034 + 236196 * t) = 108517 + 118098 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (108517 + 118098 * t) = 162776 + 177147 * t) (rfl)))))))))))))))))))))

theorem ray_3763_4096 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Profile P (22 + 32 * (3763 + 4096 * t)) := by
  unfold Profile
  rw [show 10 + 144 * (22 + 32 * (3763 + 4096 * t)) = 17343082 + 18874368 * t by omega,
      show 89 + 1296 * (22 + 32 * (3763 + 4096 * t)) = 156087737 + 169869312 * t by omega]
  exact (label hp (ray_3763_4096_left t)).trans (label hp (ray_3763_4096_right t)).symm

theorem ray_3655_4096_left (t : ℕ) :
    collatzStep^[21] (16845418 + 18874368 * t) = 158105 + 177147 * t :=
    iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (16845418 + 18874368 * t) = 8422709 + 9437184 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (8422709 + 9437184 * t) = 12634064 + 14155776 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (12634064 + 14155776 * t) = 6317032 + 7077888 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (6317032 + 7077888 * t) = 3158516 + 3538944 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (3158516 + 3538944 * t) = 1579258 + 1769472 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1579258 + 1769472 * t) = 789629 + 884736 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (789629 + 884736 * t) = 1184444 + 1327104 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1184444 + 1327104 * t) = 592222 + 663552 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (592222 + 663552 * t) = 296111 + 331776 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (296111 + 331776 * t) = 444167 + 497664 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (444167 + 497664 * t) = 666251 + 746496 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (666251 + 746496 * t) = 999377 + 1119744 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (999377 + 1119744 * t) = 1499066 + 1679616 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1499066 + 1679616 * t) = 749533 + 839808 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (749533 + 839808 * t) = 1124300 + 1259712 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1124300 + 1259712 * t) = 562150 + 629856 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (562150 + 629856 * t) = 281075 + 314928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (281075 + 314928 * t) = 421613 + 472392 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (421613 + 472392 * t) = 632420 + 708588 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (632420 + 708588 * t) = 316210 + 354294 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (316210 + 354294 * t) = 158105 + 177147 * t) (rfl)))))))))))))))))))))

theorem ray_3655_4096_right (t : ℕ) :
    collatzStep^[21] (151608761 + 169869312 * t) = 158105 + 177147 * t :=
    iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (151608761 + 169869312 * t) = 227413142 + 254803968 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (227413142 + 254803968 * t) = 113706571 + 127401984 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (113706571 + 127401984 * t) = 170559857 + 191102976 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (170559857 + 191102976 * t) = 255839786 + 286654464 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (255839786 + 286654464 * t) = 127919893 + 143327232 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (127919893 + 143327232 * t) = 191879840 + 214990848 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (191879840 + 214990848 * t) = 95939920 + 107495424 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (95939920 + 107495424 * t) = 47969960 + 53747712 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (47969960 + 53747712 * t) = 23984980 + 26873856 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (23984980 + 26873856 * t) = 11992490 + 13436928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (11992490 + 13436928 * t) = 5996245 + 6718464 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (5996245 + 6718464 * t) = 8994368 + 10077696 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (8994368 + 10077696 * t) = 4497184 + 5038848 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (4497184 + 5038848 * t) = 2248592 + 2519424 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2248592 + 2519424 * t) = 1124296 + 1259712 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1124296 + 1259712 * t) = 562148 + 629856 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (562148 + 629856 * t) = 281074 + 314928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (281074 + 314928 * t) = 140537 + 157464 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (140537 + 157464 * t) = 210806 + 236196 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (210806 + 236196 * t) = 105403 + 118098 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (105403 + 118098 * t) = 158105 + 177147 * t) (rfl)))))))))))))))))))))

theorem ray_3655_4096 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Profile P (22 + 32 * (3655 + 4096 * t)) := by
  unfold Profile
  rw [show 10 + 144 * (22 + 32 * (3655 + 4096 * t)) = 16845418 + 18874368 * t by omega,
      show 89 + 1296 * (22 + 32 * (3655 + 4096 * t)) = 151608761 + 169869312 * t by omega]
  exact (label hp (ray_3655_4096_left t)).trans (label hp (ray_3655_4096_right t)).symm

theorem ray_5571_8192_left (t : ℕ) :
    collatzStep^[22] (25674346 + 37748736 * t) = 120485 + 177147 * t :=
    iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (25674346 + 37748736 * t) = 12837173 + 18874368 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (12837173 + 18874368 * t) = 19255760 + 28311552 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (19255760 + 28311552 * t) = 9627880 + 14155776 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (9627880 + 14155776 * t) = 4813940 + 7077888 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (4813940 + 7077888 * t) = 2406970 + 3538944 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2406970 + 3538944 * t) = 1203485 + 1769472 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1203485 + 1769472 * t) = 1805228 + 2654208 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1805228 + 2654208 * t) = 902614 + 1327104 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (902614 + 1327104 * t) = 451307 + 663552 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (451307 + 663552 * t) = 676961 + 995328 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (676961 + 995328 * t) = 1015442 + 1492992 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1015442 + 1492992 * t) = 507721 + 746496 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (507721 + 746496 * t) = 761582 + 1119744 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (761582 + 1119744 * t) = 380791 + 559872 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (380791 + 559872 * t) = 571187 + 839808 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (571187 + 839808 * t) = 856781 + 1259712 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (856781 + 1259712 * t) = 1285172 + 1889568 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1285172 + 1889568 * t) = 642586 + 944784 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (642586 + 944784 * t) = 321293 + 472392 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (321293 + 472392 * t) = 481940 + 708588 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (481940 + 708588 * t) = 240970 + 354294 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (240970 + 354294 * t) = 120485 + 177147 * t) (rfl))))))))))))))))))))))

theorem ray_5571_8192_right (t : ℕ) :
    collatzStep^[22] (231069113 + 339738624 * t) = 120485 + 177147 * t :=
    iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (231069113 + 339738624 * t) = 346603670 + 509607936 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (346603670 + 509607936 * t) = 173301835 + 254803968 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (173301835 + 254803968 * t) = 259952753 + 382205952 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (259952753 + 382205952 * t) = 389929130 + 573308928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (389929130 + 573308928 * t) = 194964565 + 286654464 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (194964565 + 286654464 * t) = 292446848 + 429981696 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (292446848 + 429981696 * t) = 146223424 + 214990848 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (146223424 + 214990848 * t) = 73111712 + 107495424 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (73111712 + 107495424 * t) = 36555856 + 53747712 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (36555856 + 53747712 * t) = 18277928 + 26873856 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (18277928 + 26873856 * t) = 9138964 + 13436928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (9138964 + 13436928 * t) = 4569482 + 6718464 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (4569482 + 6718464 * t) = 2284741 + 3359232 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2284741 + 3359232 * t) = 3427112 + 5038848 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (3427112 + 5038848 * t) = 1713556 + 2519424 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1713556 + 2519424 * t) = 856778 + 1259712 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (856778 + 1259712 * t) = 428389 + 629856 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (428389 + 629856 * t) = 642584 + 944784 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (642584 + 944784 * t) = 321292 + 472392 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (321292 + 472392 * t) = 160646 + 236196 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (160646 + 236196 * t) = 80323 + 118098 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (80323 + 118098 * t) = 120485 + 177147 * t) (rfl))))))))))))))))))))))

theorem ray_5571_8192 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Profile P (22 + 32 * (5571 + 8192 * t)) := by
  unfold Profile
  rw [show 10 + 144 * (22 + 32 * (5571 + 8192 * t)) = 25674346 + 37748736 * t by omega,
      show 89 + 1296 * (22 + 32 * (5571 + 8192 * t)) = 231069113 + 339738624 * t by omega]
  exact (label hp (ray_5571_8192_left t)).trans (label hp (ray_5571_8192_right t)).symm

theorem ray_7699_8192_left (t : ℕ) :
    collatzStep^[22] (35480170 + 37748736 * t) = 166502 + 177147 * t :=
    iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (35480170 + 37748736 * t) = 17740085 + 18874368 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (17740085 + 18874368 * t) = 26610128 + 28311552 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (26610128 + 28311552 * t) = 13305064 + 14155776 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (13305064 + 14155776 * t) = 6652532 + 7077888 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (6652532 + 7077888 * t) = 3326266 + 3538944 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (3326266 + 3538944 * t) = 1663133 + 1769472 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1663133 + 1769472 * t) = 2494700 + 2654208 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2494700 + 2654208 * t) = 1247350 + 1327104 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1247350 + 1327104 * t) = 623675 + 663552 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (623675 + 663552 * t) = 935513 + 995328 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (935513 + 995328 * t) = 1403270 + 1492992 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1403270 + 1492992 * t) = 701635 + 746496 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (701635 + 746496 * t) = 1052453 + 1119744 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1052453 + 1119744 * t) = 1578680 + 1679616 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1578680 + 1679616 * t) = 789340 + 839808 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (789340 + 839808 * t) = 394670 + 419904 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (394670 + 419904 * t) = 197335 + 209952 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (197335 + 209952 * t) = 296003 + 314928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (296003 + 314928 * t) = 444005 + 472392 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (444005 + 472392 * t) = 666008 + 708588 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (666008 + 708588 * t) = 333004 + 354294 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (333004 + 354294 * t) = 166502 + 177147 * t) (rfl))))))))))))))))))))))

theorem ray_7699_8192_right (t : ℕ) :
    collatzStep^[22] (319321529 + 339738624 * t) = 166502 + 177147 * t :=
    iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (319321529 + 339738624 * t) = 478982294 + 509607936 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (478982294 + 509607936 * t) = 239491147 + 254803968 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (239491147 + 254803968 * t) = 359236721 + 382205952 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (359236721 + 382205952 * t) = 538855082 + 573308928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (538855082 + 573308928 * t) = 269427541 + 286654464 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (269427541 + 286654464 * t) = 404141312 + 429981696 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (404141312 + 429981696 * t) = 202070656 + 214990848 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (202070656 + 214990848 * t) = 101035328 + 107495424 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (101035328 + 107495424 * t) = 50517664 + 53747712 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (50517664 + 53747712 * t) = 25258832 + 26873856 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (25258832 + 26873856 * t) = 12629416 + 13436928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (12629416 + 13436928 * t) = 6314708 + 6718464 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (6314708 + 6718464 * t) = 3157354 + 3359232 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (3157354 + 3359232 * t) = 1578677 + 1679616 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1578677 + 1679616 * t) = 2368016 + 2519424 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2368016 + 2519424 * t) = 1184008 + 1259712 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1184008 + 1259712 * t) = 592004 + 629856 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (592004 + 629856 * t) = 296002 + 314928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (296002 + 314928 * t) = 148001 + 157464 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (148001 + 157464 * t) = 222002 + 236196 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (222002 + 236196 * t) = 111001 + 118098 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (111001 + 118098 * t) = 166502 + 177147 * t) (rfl))))))))))))))))))))))

theorem ray_7699_8192 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Profile P (22 + 32 * (7699 + 8192 * t)) := by
  unfold Profile
  rw [show 10 + 144 * (22 + 32 * (7699 + 8192 * t)) = 35480170 + 37748736 * t by omega,
      show 89 + 1296 * (22 + 32 * (7699 + 8192 * t)) = 319321529 + 339738624 * t by omega]
  exact (label hp (ray_7699_8192_left t)).trans (label hp (ray_7699_8192_right t)).symm

theorem ray_7123_8192_left (t : ℕ) :
    collatzStep^[22] (32825962 + 37748736 * t) = 154046 + 177147 * t :=
    iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (32825962 + 37748736 * t) = 16412981 + 18874368 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (16412981 + 18874368 * t) = 24619472 + 28311552 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (24619472 + 28311552 * t) = 12309736 + 14155776 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (12309736 + 14155776 * t) = 6154868 + 7077888 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (6154868 + 7077888 * t) = 3077434 + 3538944 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (3077434 + 3538944 * t) = 1538717 + 1769472 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1538717 + 1769472 * t) = 2308076 + 2654208 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2308076 + 2654208 * t) = 1154038 + 1327104 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1154038 + 1327104 * t) = 577019 + 663552 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (577019 + 663552 * t) = 865529 + 995328 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (865529 + 995328 * t) = 1298294 + 1492992 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1298294 + 1492992 * t) = 649147 + 746496 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (649147 + 746496 * t) = 973721 + 1119744 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (973721 + 1119744 * t) = 1460582 + 1679616 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1460582 + 1679616 * t) = 730291 + 839808 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (730291 + 839808 * t) = 1095437 + 1259712 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1095437 + 1259712 * t) = 1643156 + 1889568 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1643156 + 1889568 * t) = 821578 + 944784 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (821578 + 944784 * t) = 410789 + 472392 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (410789 + 472392 * t) = 616184 + 708588 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (616184 + 708588 * t) = 308092 + 354294 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (308092 + 354294 * t) = 154046 + 177147 * t) (rfl))))))))))))))))))))))

theorem ray_7123_8192_right (t : ℕ) :
    collatzStep^[22] (295433657 + 339738624 * t) = 154046 + 177147 * t :=
    iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (295433657 + 339738624 * t) = 443150486 + 509607936 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (443150486 + 509607936 * t) = 221575243 + 254803968 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (221575243 + 254803968 * t) = 332362865 + 382205952 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (332362865 + 382205952 * t) = 498544298 + 573308928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (498544298 + 573308928 * t) = 249272149 + 286654464 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (249272149 + 286654464 * t) = 373908224 + 429981696 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (373908224 + 429981696 * t) = 186954112 + 214990848 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (186954112 + 214990848 * t) = 93477056 + 107495424 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (93477056 + 107495424 * t) = 46738528 + 53747712 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (46738528 + 53747712 * t) = 23369264 + 26873856 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (23369264 + 26873856 * t) = 11684632 + 13436928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (11684632 + 13436928 * t) = 5842316 + 6718464 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (5842316 + 6718464 * t) = 2921158 + 3359232 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2921158 + 3359232 * t) = 1460579 + 1679616 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1460579 + 1679616 * t) = 2190869 + 2519424 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2190869 + 2519424 * t) = 3286304 + 3779136 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (3286304 + 3779136 * t) = 1643152 + 1889568 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1643152 + 1889568 * t) = 821576 + 944784 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (821576 + 944784 * t) = 410788 + 472392 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (410788 + 472392 * t) = 205394 + 236196 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (205394 + 236196 * t) = 102697 + 118098 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (102697 + 118098 * t) = 154046 + 177147 * t) (rfl))))))))))))))))))))))

theorem ray_7123_8192 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Profile P (22 + 32 * (7123 + 8192 * t)) := by
  unfold Profile
  rw [show 10 + 144 * (22 + 32 * (7123 + 8192 * t)) = 32825962 + 37748736 * t by omega,
      show 89 + 1296 * (22 + 32 * (7123 + 8192 * t)) = 295433657 + 339738624 * t by omega]
  exact (label hp (ray_7123_8192_left t)).trans (label hp (ray_7123_8192_right t)).symm

theorem ray_2739_8192_left (t : ℕ) :
    collatzStep^[22] (12624490 + 37748736 * t) = 177734 + 531441 * t :=
    iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (12624490 + 37748736 * t) = 6312245 + 18874368 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (6312245 + 18874368 * t) = 9468368 + 28311552 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (9468368 + 28311552 * t) = 4734184 + 14155776 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (4734184 + 14155776 * t) = 2367092 + 7077888 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2367092 + 7077888 * t) = 1183546 + 3538944 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1183546 + 3538944 * t) = 591773 + 1769472 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (591773 + 1769472 * t) = 887660 + 2654208 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (887660 + 2654208 * t) = 443830 + 1327104 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (443830 + 1327104 * t) = 221915 + 663552 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (221915 + 663552 * t) = 332873 + 995328 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (332873 + 995328 * t) = 499310 + 1492992 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (499310 + 1492992 * t) = 249655 + 746496 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (249655 + 746496 * t) = 374483 + 1119744 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (374483 + 1119744 * t) = 561725 + 1679616 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (561725 + 1679616 * t) = 842588 + 2519424 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (842588 + 2519424 * t) = 421294 + 1259712 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (421294 + 1259712 * t) = 210647 + 629856 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (210647 + 629856 * t) = 315971 + 944784 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (315971 + 944784 * t) = 473957 + 1417176 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (473957 + 1417176 * t) = 710936 + 2125764 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (710936 + 2125764 * t) = 355468 + 1062882 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (355468 + 1062882 * t) = 177734 + 531441 * t) (rfl))))))))))))))))))))))

theorem ray_2739_8192_right (t : ℕ) :
    collatzStep^[22] (113620409 + 339738624 * t) = 177734 + 531441 * t :=
    iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (113620409 + 339738624 * t) = 170430614 + 509607936 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (170430614 + 509607936 * t) = 85215307 + 254803968 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (85215307 + 254803968 * t) = 127822961 + 382205952 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (127822961 + 382205952 * t) = 191734442 + 573308928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (191734442 + 573308928 * t) = 95867221 + 286654464 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (95867221 + 286654464 * t) = 143800832 + 429981696 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (143800832 + 429981696 * t) = 71900416 + 214990848 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (71900416 + 214990848 * t) = 35950208 + 107495424 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (35950208 + 107495424 * t) = 17975104 + 53747712 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (17975104 + 53747712 * t) = 8987552 + 26873856 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (8987552 + 26873856 * t) = 4493776 + 13436928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (4493776 + 13436928 * t) = 2246888 + 6718464 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2246888 + 6718464 * t) = 1123444 + 3359232 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1123444 + 3359232 * t) = 561722 + 1679616 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (561722 + 1679616 * t) = 280861 + 839808 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (280861 + 839808 * t) = 421292 + 1259712 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (421292 + 1259712 * t) = 210646 + 629856 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (210646 + 629856 * t) = 105323 + 314928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (105323 + 314928 * t) = 157985 + 472392 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (157985 + 472392 * t) = 236978 + 708588 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (236978 + 708588 * t) = 118489 + 354294 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (118489 + 354294 * t) = 177734 + 531441 * t) (rfl))))))))))))))))))))))

theorem ray_2739_8192 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Profile P (22 + 32 * (2739 + 8192 * t)) := by
  unfold Profile
  rw [show 10 + 144 * (22 + 32 * (2739 + 8192 * t)) = 12624490 + 37748736 * t by omega,
      show 89 + 1296 * (22 + 32 * (2739 + 8192 * t)) = 113620409 + 339738624 * t by omega]
  exact (label hp (ray_2739_8192_left t)).trans (label hp (ray_2739_8192_right t)).symm

theorem ray_4019_8192_left (t : ℕ) :
    collatzStep^[22] (18522730 + 37748736 * t) = 86924 + 177147 * t :=
    iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (18522730 + 37748736 * t) = 9261365 + 18874368 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (9261365 + 18874368 * t) = 13892048 + 28311552 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (13892048 + 28311552 * t) = 6946024 + 14155776 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (6946024 + 14155776 * t) = 3473012 + 7077888 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (3473012 + 7077888 * t) = 1736506 + 3538944 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1736506 + 3538944 * t) = 868253 + 1769472 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (868253 + 1769472 * t) = 1302380 + 2654208 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1302380 + 2654208 * t) = 651190 + 1327104 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (651190 + 1327104 * t) = 325595 + 663552 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (325595 + 663552 * t) = 488393 + 995328 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (488393 + 995328 * t) = 732590 + 1492992 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (732590 + 1492992 * t) = 366295 + 746496 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (366295 + 746496 * t) = 549443 + 1119744 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (549443 + 1119744 * t) = 824165 + 1679616 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (824165 + 1679616 * t) = 1236248 + 2519424 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1236248 + 2519424 * t) = 618124 + 1259712 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (618124 + 1259712 * t) = 309062 + 629856 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (309062 + 629856 * t) = 154531 + 314928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (154531 + 314928 * t) = 231797 + 472392 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (231797 + 472392 * t) = 347696 + 708588 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (347696 + 708588 * t) = 173848 + 354294 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (173848 + 354294 * t) = 86924 + 177147 * t) (rfl))))))))))))))))))))))

theorem ray_4019_8192_right (t : ℕ) :
    collatzStep^[22] (166704569 + 339738624 * t) = 86924 + 177147 * t :=
    iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (166704569 + 339738624 * t) = 250056854 + 509607936 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (250056854 + 509607936 * t) = 125028427 + 254803968 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (125028427 + 254803968 * t) = 187542641 + 382205952 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (187542641 + 382205952 * t) = 281313962 + 573308928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (281313962 + 573308928 * t) = 140656981 + 286654464 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (140656981 + 286654464 * t) = 210985472 + 429981696 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (210985472 + 429981696 * t) = 105492736 + 214990848 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (105492736 + 214990848 * t) = 52746368 + 107495424 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (52746368 + 107495424 * t) = 26373184 + 53747712 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (26373184 + 53747712 * t) = 13186592 + 26873856 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (13186592 + 26873856 * t) = 6593296 + 13436928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (6593296 + 13436928 * t) = 3296648 + 6718464 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (3296648 + 6718464 * t) = 1648324 + 3359232 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1648324 + 3359232 * t) = 824162 + 1679616 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (824162 + 1679616 * t) = 412081 + 839808 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (412081 + 839808 * t) = 618122 + 1259712 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (618122 + 1259712 * t) = 309061 + 629856 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (309061 + 629856 * t) = 463592 + 944784 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (463592 + 944784 * t) = 231796 + 472392 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (231796 + 472392 * t) = 115898 + 236196 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (115898 + 236196 * t) = 57949 + 118098 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (57949 + 118098 * t) = 86924 + 177147 * t) (rfl))))))))))))))))))))))

theorem ray_4019_8192 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Profile P (22 + 32 * (4019 + 8192 * t)) := by
  unfold Profile
  rw [show 10 + 144 * (22 + 32 * (4019 + 8192 * t)) = 18522730 + 37748736 * t by omega,
      show 89 + 1296 * (22 + 32 * (4019 + 8192 * t)) = 166704569 + 339738624 * t by omega]
  exact (label hp (ray_4019_8192_left t)).trans (label hp (ray_4019_8192_right t)).symm

theorem ray_6727_8192_left (t : ℕ) :
    collatzStep^[22] (31001194 + 37748736 * t) = 436448 + 531441 * t :=
    iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (31001194 + 37748736 * t) = 15500597 + 18874368 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (15500597 + 18874368 * t) = 23250896 + 28311552 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (23250896 + 28311552 * t) = 11625448 + 14155776 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (11625448 + 14155776 * t) = 5812724 + 7077888 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (5812724 + 7077888 * t) = 2906362 + 3538944 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2906362 + 3538944 * t) = 1453181 + 1769472 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1453181 + 1769472 * t) = 2179772 + 2654208 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2179772 + 2654208 * t) = 1089886 + 1327104 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1089886 + 1327104 * t) = 544943 + 663552 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (544943 + 663552 * t) = 817415 + 995328 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (817415 + 995328 * t) = 1226123 + 1492992 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1226123 + 1492992 * t) = 1839185 + 2239488 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1839185 + 2239488 * t) = 2758778 + 3359232 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2758778 + 3359232 * t) = 1379389 + 1679616 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1379389 + 1679616 * t) = 2069084 + 2519424 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2069084 + 2519424 * t) = 1034542 + 1259712 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1034542 + 1259712 * t) = 517271 + 629856 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (517271 + 629856 * t) = 775907 + 944784 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (775907 + 944784 * t) = 1163861 + 1417176 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1163861 + 1417176 * t) = 1745792 + 2125764 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1745792 + 2125764 * t) = 872896 + 1062882 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (872896 + 1062882 * t) = 436448 + 531441 * t) (rfl))))))))))))))))))))))

theorem ray_6727_8192_right (t : ℕ) :
    collatzStep^[22] (279010745 + 339738624 * t) = 436448 + 531441 * t :=
    iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (279010745 + 339738624 * t) = 418516118 + 509607936 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (418516118 + 509607936 * t) = 209258059 + 254803968 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (209258059 + 254803968 * t) = 313887089 + 382205952 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (313887089 + 382205952 * t) = 470830634 + 573308928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (470830634 + 573308928 * t) = 235415317 + 286654464 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (235415317 + 286654464 * t) = 353122976 + 429981696 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (353122976 + 429981696 * t) = 176561488 + 214990848 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (176561488 + 214990848 * t) = 88280744 + 107495424 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (88280744 + 107495424 * t) = 44140372 + 53747712 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (44140372 + 53747712 * t) = 22070186 + 26873856 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (22070186 + 26873856 * t) = 11035093 + 13436928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (11035093 + 13436928 * t) = 16552640 + 20155392 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (16552640 + 20155392 * t) = 8276320 + 10077696 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (8276320 + 10077696 * t) = 4138160 + 5038848 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (4138160 + 5038848 * t) = 2069080 + 2519424 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2069080 + 2519424 * t) = 1034540 + 1259712 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1034540 + 1259712 * t) = 517270 + 629856 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (517270 + 629856 * t) = 258635 + 314928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (258635 + 314928 * t) = 387953 + 472392 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (387953 + 472392 * t) = 581930 + 708588 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (581930 + 708588 * t) = 290965 + 354294 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (290965 + 354294 * t) = 436448 + 531441 * t) (rfl))))))))))))))))))))))

theorem ray_6727_8192 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Profile P (22 + 32 * (6727 + 8192 * t)) := by
  unfold Profile
  rw [show 10 + 144 * (22 + 32 * (6727 + 8192 * t)) = 31001194 + 37748736 * t by omega,
      show 89 + 1296 * (22 + 32 * (6727 + 8192 * t)) = 279010745 + 339738624 * t by omega]
  exact (label hp (ray_6727_8192_left t)).trans (label hp (ray_6727_8192_right t)).symm

theorem ray_8007_8192_left (t : ℕ) :
    collatzStep^[22] (36899434 + 37748736 * t) = 173162 + 177147 * t :=
    iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (36899434 + 37748736 * t) = 18449717 + 18874368 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (18449717 + 18874368 * t) = 27674576 + 28311552 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (27674576 + 28311552 * t) = 13837288 + 14155776 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (13837288 + 14155776 * t) = 6918644 + 7077888 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (6918644 + 7077888 * t) = 3459322 + 3538944 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (3459322 + 3538944 * t) = 1729661 + 1769472 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1729661 + 1769472 * t) = 2594492 + 2654208 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2594492 + 2654208 * t) = 1297246 + 1327104 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1297246 + 1327104 * t) = 648623 + 663552 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (648623 + 663552 * t) = 972935 + 995328 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (972935 + 995328 * t) = 1459403 + 1492992 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1459403 + 1492992 * t) = 2189105 + 2239488 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2189105 + 2239488 * t) = 3283658 + 3359232 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (3283658 + 3359232 * t) = 1641829 + 1679616 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1641829 + 1679616 * t) = 2462744 + 2519424 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2462744 + 2519424 * t) = 1231372 + 1259712 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1231372 + 1259712 * t) = 615686 + 629856 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (615686 + 629856 * t) = 307843 + 314928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (307843 + 314928 * t) = 461765 + 472392 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (461765 + 472392 * t) = 692648 + 708588 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (692648 + 708588 * t) = 346324 + 354294 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (346324 + 354294 * t) = 173162 + 177147 * t) (rfl))))))))))))))))))))))

theorem ray_8007_8192_right (t : ℕ) :
    collatzStep^[22] (332094905 + 339738624 * t) = 173162 + 177147 * t :=
    iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (332094905 + 339738624 * t) = 498142358 + 509607936 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (498142358 + 509607936 * t) = 249071179 + 254803968 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (249071179 + 254803968 * t) = 373606769 + 382205952 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (373606769 + 382205952 * t) = 560410154 + 573308928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (560410154 + 573308928 * t) = 280205077 + 286654464 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (280205077 + 286654464 * t) = 420307616 + 429981696 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (420307616 + 429981696 * t) = 210153808 + 214990848 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (210153808 + 214990848 * t) = 105076904 + 107495424 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (105076904 + 107495424 * t) = 52538452 + 53747712 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (52538452 + 53747712 * t) = 26269226 + 26873856 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (26269226 + 26873856 * t) = 13134613 + 13436928 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (13134613 + 13436928 * t) = 19701920 + 20155392 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (19701920 + 20155392 * t) = 9850960 + 10077696 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (9850960 + 10077696 * t) = 4925480 + 5038848 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (4925480 + 5038848 * t) = 2462740 + 2519424 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2462740 + 2519424 * t) = 1231370 + 1259712 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1231370 + 1259712 * t) = 615685 + 629856 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (615685 + 629856 * t) = 923528 + 944784 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (923528 + 944784 * t) = 461764 + 472392 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (461764 + 472392 * t) = 230882 + 236196 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (230882 + 236196 * t) = 115441 + 118098 * t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (115441 + 118098 * t) = 173162 + 177147 * t) (rfl))))))))))))))))))))))

theorem ray_8007_8192 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    Profile P (22 + 32 * (8007 + 8192 * t)) := by
  unfold Profile
  rw [show 10 + 144 * (22 + 32 * (8007 + 8192 * t)) = 36899434 + 37748736 * t by omega,
      show 89 + 1296 * (22 + 32 * (8007 + 8192 * t)) = 332094905 + 339738624 * t by omega]
  exact (label hp (ray_8007_8192_left t)).trans (label hp (ray_8007_8192_right t)).symm

/-- Gate-free coverage: 21 out of 8192 j residues in this subfamily. -/
def Covered (j : ℕ) : Prop :=
  j % 2048 = 1203 ∨
  j % 2048 = 1095 ∨
  j % 4096 = 2579 ∨
  j % 4096 = 3763 ∨
  j % 4096 = 3655 ∨
  j % 8192 = 5571 ∨
  j % 8192 = 7699 ∨
  j % 8192 = 7123 ∨
  j % 8192 = 2739 ∨
  j % 8192 = 4019 ∨
  j % 8192 = 6727 ∨
  j % 8192 = 8007

theorem profile_of_covered {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (j : ℕ) (h : Covered j) :
    Profile P (22 + 32 * j) := by
  unfold Covered at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  · rw [show j = 1203 + 2048 * (j / 2048) by omega]
    exact ray_1203_2048 hp (j / 2048)
  · rw [show j = 1095 + 2048 * (j / 2048) by omega]
    exact ray_1095_2048 hp (j / 2048)
  · rw [show j = 2579 + 4096 * (j / 4096) by omega]
    exact ray_2579_4096 hp (j / 4096)
  · rw [show j = 3763 + 4096 * (j / 4096) by omega]
    exact ray_3763_4096 hp (j / 4096)
  · rw [show j = 3655 + 4096 * (j / 4096) by omega]
    exact ray_3655_4096 hp (j / 4096)
  · rw [show j = 5571 + 8192 * (j / 8192) by omega]
    exact ray_5571_8192 hp (j / 8192)
  · rw [show j = 7699 + 8192 * (j / 8192) by omega]
    exact ray_7699_8192 hp (j / 8192)
  · rw [show j = 7123 + 8192 * (j / 8192) by omega]
    exact ray_7123_8192 hp (j / 8192)
  · rw [show j = 2739 + 8192 * (j / 8192) by omega]
    exact ray_2739_8192 hp (j / 8192)
  · rw [show j = 4019 + 8192 * (j / 8192) by omega]
    exact ray_4019_8192 hp (j / 8192)
  · rw [show j = 6727 + 8192 * (j / 8192) by omega]
    exact ray_6727_8192 hp (j / 8192)
  · rw [show j = 8007 + 8192 * (j / 8192) by omega]
    exact ray_8007_8192 hp (j / 8192)

end Collatz.PrincipiaGateFree

#print axioms Collatz.PrincipiaGateFree.profile_of_covered
