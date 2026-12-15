import Lean
namespace CollatzAtlasDepth
def step (n : Nat) : Nat := if n % 2 = 0 then n/2 else (3*n+1)/2
def iter : Nat → Nat → Nat
  | 0, n => n
  | k+1, n => step (iter k n)

def within : Nat → Nat → Nat → Prop
  | 0, y, m => m = y
  | k+1, y, m => m = y ∨ within k (2*y) m ∨
      ∃ z, 3*z+1 = 2*y ∧ within k z m

theorem within_iter (k i m : Nat) (h : i ≤ k) : within k (iter i m) m := by
  induction k generalizing i with
  | zero =>
    have he : i = 0 := by omega
    subst i
    rfl
  | succ k ih =>
    cases i with
    | zero => exact Or.inl rfl
    | succ i =>
      have hw := ih i (by omega)
      rw [iter, within]
      unfold step
      split
      · rename_i hp
        right; left
        rwa [show 2*(iter i m/2)=iter i m by omega]
      · rename_i hp
        exact Or.inr (Or.inr ⟨iter i m, by omega, hw⟩)

theorem lower0 (q m : Nat) (h : within 5 (12879 + 15552 * q) m) : (12879 + 15552 * q) ≤ m := by
  rw [within] at h
  rcases h with hh0 | he0 | ⟨v0, eq0, ho0⟩
  · omega
  · have e0 : 2 * (12879 + 15552 * q) = (25758 + 31104 * q) := by omega
    rw [e0] at he0
    rw [within] at he0
    rcases he0 with hh1 | he1 | ⟨v1, eq1, ho1⟩
    · omega
    · have e1 : 2 * (25758 + 31104 * q) = (51516 + 62208 * q) := by omega
      rw [e1] at he1
      rw [within] at he1
      rcases he1 with hh2 | he2 | ⟨v2, eq2, ho2⟩
      · omega
      · have e2 : 2 * (51516 + 62208 * q) = (103032 + 124416 * q) := by omega
        rw [e2] at he2
        rw [within] at he2
        rcases he2 with hh3 | he3 | ⟨v3, eq3, ho3⟩
        · omega
        · have e3 : 2 * (103032 + 124416 * q) = (206064 + 248832 * q) := by omega
          rw [e3] at he3
          rw [within] at he3
          rcases he3 with hh4 | he4 | ⟨v4, eq4, ho4⟩
          · omega
          · have e4 : 2 * (206064 + 248832 * q) = (412128 + 497664 * q) := by omega
            rw [e4] at he4
            rw [within] at he4
            omega
          · omega
        · omega
      · omega
    · omega
  · omega

theorem lower1 (q m : Nat) (h : within 5 (19319 + 23328 * q) m) : (12879 + 15552 * q) ≤ m := by
  rw [within] at h
  rcases h with hh5 | he5 | ⟨v5, eq5, ho5⟩
  · omega
  · have e5 : 2 * (19319 + 23328 * q) = (38638 + 46656 * q) := by omega
    rw [e5] at he5
    rw [within] at he5
    rcases he5 with hh6 | he6 | ⟨v6, eq6, ho6⟩
    · omega
    · have e6 : 2 * (38638 + 46656 * q) = (77276 + 93312 * q) := by omega
      rw [e6] at he6
      rw [within] at he6
      rcases he6 with hh7 | he7 | ⟨v7, eq7, ho7⟩
      · omega
      · have e7 : 2 * (77276 + 93312 * q) = (154552 + 186624 * q) := by omega
        rw [e7] at he7
        rw [within] at he7
        rcases he7 with hh8 | he8 | ⟨v8, eq8, ho8⟩
        · omega
        · have e8 : 2 * (154552 + 186624 * q) = (309104 + 373248 * q) := by omega
          rw [e8] at he8
          rw [within] at he8
          rcases he8 with hh9 | he9 | ⟨v9, eq9, ho9⟩
          · omega
          · have e9 : 2 * (309104 + 373248 * q) = (618208 + 746496 * q) := by omega
            rw [e9] at he9
            rw [within] at he9
            omega
          · have o9 : v9 = (206069 + 248832 * q) := by omega
            subst v9
            try rw [within] at ho9
            omega
        · omega
      · have o7 : v7 = (51517 + 62208 * q) := by omega
        subst v7
        try rw [within] at ho7
        rcases ho7 with hh10 | he10 | ⟨v10, eq10, ho10⟩
        · omega
        · have e10 : 2 * (51517 + 62208 * q) = (103034 + 124416 * q) := by omega
          rw [e10] at he10
          rw [within] at he10
          rcases he10 with hh11 | he11 | ⟨v11, eq11, ho11⟩
          · omega
          · have e11 : 2 * (103034 + 124416 * q) = (206068 + 248832 * q) := by omega
            rw [e11] at he11
            rw [within] at he11
            omega
          · have o11 : v11 = (68689 + 82944 * q) := by omega
            subst v11
            try rw [within] at ho11
            omega
        · omega
    · omega
  · have o5 : v5 = (12879 + 15552 * q) := by omega
    subst v5
    try rw [within] at ho5
    rcases ho5 with hh12 | he12 | ⟨v12, eq12, ho12⟩
    · omega
    · have e12 : 2 * (12879 + 15552 * q) = (25758 + 31104 * q) := by omega
      rw [e12] at he12
      rw [within] at he12
      rcases he12 with hh13 | he13 | ⟨v13, eq13, ho13⟩
      · omega
      · have e13 : 2 * (25758 + 31104 * q) = (51516 + 62208 * q) := by omega
        rw [e13] at he13
        rw [within] at he13
        rcases he13 with hh14 | he14 | ⟨v14, eq14, ho14⟩
        · omega
        · have e14 : 2 * (51516 + 62208 * q) = (103032 + 124416 * q) := by omega
          rw [e14] at he14
          rw [within] at he14
          rcases he14 with hh15 | he15 | ⟨v15, eq15, ho15⟩
          · omega
          · have e15 : 2 * (103032 + 124416 * q) = (206064 + 248832 * q) := by omega
            rw [e15] at he15
            rw [within] at he15
            omega
          · omega
        · omega
      · omega
    · omega

theorem lower2 (q m : Nat) (h : within 5 (28979 + 34992 * q) m) : (12879 + 15552 * q) ≤ m := by
  rw [within] at h
  rcases h with hh16 | he16 | ⟨v16, eq16, ho16⟩
  · omega
  · have e16 : 2 * (28979 + 34992 * q) = (57958 + 69984 * q) := by omega
    rw [e16] at he16
    rw [within] at he16
    rcases he16 with hh17 | he17 | ⟨v17, eq17, ho17⟩
    · omega
    · have e17 : 2 * (57958 + 69984 * q) = (115916 + 139968 * q) := by omega
      rw [e17] at he17
      rw [within] at he17
      rcases he17 with hh18 | he18 | ⟨v18, eq18, ho18⟩
      · omega
      · have e18 : 2 * (115916 + 139968 * q) = (231832 + 279936 * q) := by omega
        rw [e18] at he18
        rw [within] at he18
        rcases he18 with hh19 | he19 | ⟨v19, eq19, ho19⟩
        · omega
        · have e19 : 2 * (231832 + 279936 * q) = (463664 + 559872 * q) := by omega
          rw [e19] at he19
          rw [within] at he19
          rcases he19 with hh20 | he20 | ⟨v20, eq20, ho20⟩
          · omega
          · have e20 : 2 * (463664 + 559872 * q) = (927328 + 1119744 * q) := by omega
            rw [e20] at he20
            rw [within] at he20
            omega
          · have o20 : v20 = (309109 + 373248 * q) := by omega
            subst v20
            try rw [within] at ho20
            omega
        · omega
      · have o18 : v18 = (77277 + 93312 * q) := by omega
        subst v18
        try rw [within] at ho18
        rcases ho18 with hh21 | he21 | ⟨v21, eq21, ho21⟩
        · omega
        · have e21 : 2 * (77277 + 93312 * q) = (154554 + 186624 * q) := by omega
          rw [e21] at he21
          rw [within] at he21
          rcases he21 with hh22 | he22 | ⟨v22, eq22, ho22⟩
          · omega
          · have e22 : 2 * (154554 + 186624 * q) = (309108 + 373248 * q) := by omega
            rw [e22] at he22
            rw [within] at he22
            omega
          · omega
        · omega
    · omega
  · have o16 : v16 = (19319 + 23328 * q) := by omega
    subst v16
    try rw [within] at ho16
    rcases ho16 with hh23 | he23 | ⟨v23, eq23, ho23⟩
    · omega
    · have e23 : 2 * (19319 + 23328 * q) = (38638 + 46656 * q) := by omega
      rw [e23] at he23
      rw [within] at he23
      rcases he23 with hh24 | he24 | ⟨v24, eq24, ho24⟩
      · omega
      · have e24 : 2 * (38638 + 46656 * q) = (77276 + 93312 * q) := by omega
        rw [e24] at he24
        rw [within] at he24
        rcases he24 with hh25 | he25 | ⟨v25, eq25, ho25⟩
        · omega
        · have e25 : 2 * (77276 + 93312 * q) = (154552 + 186624 * q) := by omega
          rw [e25] at he25
          rw [within] at he25
          rcases he25 with hh26 | he26 | ⟨v26, eq26, ho26⟩
          · omega
          · have e26 : 2 * (154552 + 186624 * q) = (309104 + 373248 * q) := by omega
            rw [e26] at he26
            rw [within] at he26
            omega
          · omega
        · have o25 : v25 = (51517 + 62208 * q) := by omega
          subst v25
          try rw [within] at ho25
          rcases ho25 with hh27 | he27 | ⟨v27, eq27, ho27⟩
          · omega
          · have e27 : 2 * (51517 + 62208 * q) = (103034 + 124416 * q) := by omega
            rw [e27] at he27
            rw [within] at he27
            omega
          · omega
      · omega
    · have o23 : v23 = (12879 + 15552 * q) := by omega
      subst v23
      try rw [within] at ho23
      rcases ho23 with hh28 | he28 | ⟨v28, eq28, ho28⟩
      · omega
      · have e28 : 2 * (12879 + 15552 * q) = (25758 + 31104 * q) := by omega
        rw [e28] at he28
        rw [within] at he28
        rcases he28 with hh29 | he29 | ⟨v29, eq29, ho29⟩
        · omega
        · have e29 : 2 * (25758 + 31104 * q) = (51516 + 62208 * q) := by omega
          rw [e29] at he29
          rw [within] at he29
          rcases he29 with hh30 | he30 | ⟨v30, eq30, ho30⟩
          · omega
          · have e30 : 2 * (51516 + 62208 * q) = (103032 + 124416 * q) := by omega
            rw [e30] at he30
            rw [within] at he30
            omega
          · omega
        · omega
      · omega

theorem lower3 (q m : Nat) (h : within 5 (43469 + 52488 * q) m) : (12879 + 15552 * q) ≤ m := by
  rw [within] at h
  rcases h with hh31 | he31 | ⟨v31, eq31, ho31⟩
  · omega
  · have e31 : 2 * (43469 + 52488 * q) = (86938 + 104976 * q) := by omega
    rw [e31] at he31
    rw [within] at he31
    rcases he31 with hh32 | he32 | ⟨v32, eq32, ho32⟩
    · omega
    · have e32 : 2 * (86938 + 104976 * q) = (173876 + 209952 * q) := by omega
      rw [e32] at he32
      rw [within] at he32
      rcases he32 with hh33 | he33 | ⟨v33, eq33, ho33⟩
      · omega
      · have e33 : 2 * (173876 + 209952 * q) = (347752 + 419904 * q) := by omega
        rw [e33] at he33
        rw [within] at he33
        rcases he33 with hh34 | he34 | ⟨v34, eq34, ho34⟩
        · omega
        · have e34 : 2 * (347752 + 419904 * q) = (695504 + 839808 * q) := by omega
          rw [e34] at he34
          rw [within] at he34
          rcases he34 with hh35 | he35 | ⟨v35, eq35, ho35⟩
          · omega
          · have e35 : 2 * (695504 + 839808 * q) = (1391008 + 1679616 * q) := by omega
            rw [e35] at he35
            rw [within] at he35
            omega
          · have o35 : v35 = (463669 + 559872 * q) := by omega
            subst v35
            try rw [within] at ho35
            omega
        · omega
      · have o33 : v33 = (115917 + 139968 * q) := by omega
        subst v33
        try rw [within] at ho33
        rcases ho33 with hh36 | he36 | ⟨v36, eq36, ho36⟩
        · omega
        · have e36 : 2 * (115917 + 139968 * q) = (231834 + 279936 * q) := by omega
          rw [e36] at he36
          rw [within] at he36
          rcases he36 with hh37 | he37 | ⟨v37, eq37, ho37⟩
          · omega
          · have e37 : 2 * (231834 + 279936 * q) = (463668 + 559872 * q) := by omega
            rw [e37] at he37
            rw [within] at he37
            omega
          · omega
        · omega
    · omega
  · have o31 : v31 = (28979 + 34992 * q) := by omega
    subst v31
    try rw [within] at ho31
    rcases ho31 with hh38 | he38 | ⟨v38, eq38, ho38⟩
    · omega
    · have e38 : 2 * (28979 + 34992 * q) = (57958 + 69984 * q) := by omega
      rw [e38] at he38
      rw [within] at he38
      rcases he38 with hh39 | he39 | ⟨v39, eq39, ho39⟩
      · omega
      · have e39 : 2 * (57958 + 69984 * q) = (115916 + 139968 * q) := by omega
        rw [e39] at he39
        rw [within] at he39
        rcases he39 with hh40 | he40 | ⟨v40, eq40, ho40⟩
        · omega
        · have e40 : 2 * (115916 + 139968 * q) = (231832 + 279936 * q) := by omega
          rw [e40] at he40
          rw [within] at he40
          rcases he40 with hh41 | he41 | ⟨v41, eq41, ho41⟩
          · omega
          · have e41 : 2 * (231832 + 279936 * q) = (463664 + 559872 * q) := by omega
            rw [e41] at he41
            rw [within] at he41
            omega
          · omega
        · have o40 : v40 = (77277 + 93312 * q) := by omega
          subst v40
          try rw [within] at ho40
          rcases ho40 with hh42 | he42 | ⟨v42, eq42, ho42⟩
          · omega
          · have e42 : 2 * (77277 + 93312 * q) = (154554 + 186624 * q) := by omega
            rw [e42] at he42
            rw [within] at he42
            omega
          · omega
      · omega
    · have o38 : v38 = (19319 + 23328 * q) := by omega
      subst v38
      try rw [within] at ho38
      rcases ho38 with hh43 | he43 | ⟨v43, eq43, ho43⟩
      · omega
      · have e43 : 2 * (19319 + 23328 * q) = (38638 + 46656 * q) := by omega
        rw [e43] at he43
        rw [within] at he43
        rcases he43 with hh44 | he44 | ⟨v44, eq44, ho44⟩
        · omega
        · have e44 : 2 * (38638 + 46656 * q) = (77276 + 93312 * q) := by omega
          rw [e44] at he44
          rw [within] at he44
          rcases he44 with hh45 | he45 | ⟨v45, eq45, ho45⟩
          · omega
          · have e45 : 2 * (77276 + 93312 * q) = (154552 + 186624 * q) := by omega
            rw [e45] at he45
            rw [within] at he45
            omega
          · have o45 : v45 = (51517 + 62208 * q) := by omega
            subst v45
            try rw [within] at ho45
            omega
        · omega
      · have o43 : v43 = (12879 + 15552 * q) := by omega
        subst v43
        try rw [within] at ho43
        rcases ho43 with hh46 | he46 | ⟨v46, eq46, ho46⟩
        · omega
        · have e46 : 2 * (12879 + 15552 * q) = (25758 + 31104 * q) := by omega
          rw [e46] at he46
          rw [within] at he46
          rcases he46 with hh47 | he47 | ⟨v47, eq47, ho47⟩
          · omega
          · have e47 : 2 * (25758 + 31104 * q) = (51516 + 62208 * q) := by omega
            rw [e47] at he47
            rw [within] at he47
            omega
          · omega
        · omega

theorem lower4 (q m : Nat) (h : within 5 (65204 + 78732 * q) m) : (12879 + 15552 * q) ≤ m := by
  rw [within] at h
  rcases h with hh48 | he48 | ⟨v48, eq48, ho48⟩
  · omega
  · have e48 : 2 * (65204 + 78732 * q) = (130408 + 157464 * q) := by omega
    rw [e48] at he48
    rw [within] at he48
    rcases he48 with hh49 | he49 | ⟨v49, eq49, ho49⟩
    · omega
    · have e49 : 2 * (130408 + 157464 * q) = (260816 + 314928 * q) := by omega
      rw [e49] at he49
      rw [within] at he49
      rcases he49 with hh50 | he50 | ⟨v50, eq50, ho50⟩
      · omega
      · have e50 : 2 * (260816 + 314928 * q) = (521632 + 629856 * q) := by omega
        rw [e50] at he50
        rw [within] at he50
        rcases he50 with hh51 | he51 | ⟨v51, eq51, ho51⟩
        · omega
        · have e51 : 2 * (521632 + 629856 * q) = (1043264 + 1259712 * q) := by omega
          rw [e51] at he51
          rw [within] at he51
          rcases he51 with hh52 | he52 | ⟨v52, eq52, ho52⟩
          · omega
          · have e52 : 2 * (1043264 + 1259712 * q) = (2086528 + 2519424 * q) := by omega
            rw [e52] at he52
            rw [within] at he52
            omega
          · have o52 : v52 = (695509 + 839808 * q) := by omega
            subst v52
            try rw [within] at ho52
            omega
        · omega
      · have o50 : v50 = (173877 + 209952 * q) := by omega
        subst v50
        try rw [within] at ho50
        rcases ho50 with hh53 | he53 | ⟨v53, eq53, ho53⟩
        · omega
        · have e53 : 2 * (173877 + 209952 * q) = (347754 + 419904 * q) := by omega
          rw [e53] at he53
          rw [within] at he53
          rcases he53 with hh54 | he54 | ⟨v54, eq54, ho54⟩
          · omega
          · have e54 : 2 * (347754 + 419904 * q) = (695508 + 839808 * q) := by omega
            rw [e54] at he54
            rw [within] at he54
            omega
          · omega
        · omega
    · omega
  · have o48 : v48 = (43469 + 52488 * q) := by omega
    subst v48
    try rw [within] at ho48
    rcases ho48 with hh55 | he55 | ⟨v55, eq55, ho55⟩
    · omega
    · have e55 : 2 * (43469 + 52488 * q) = (86938 + 104976 * q) := by omega
      rw [e55] at he55
      rw [within] at he55
      rcases he55 with hh56 | he56 | ⟨v56, eq56, ho56⟩
      · omega
      · have e56 : 2 * (86938 + 104976 * q) = (173876 + 209952 * q) := by omega
        rw [e56] at he56
        rw [within] at he56
        rcases he56 with hh57 | he57 | ⟨v57, eq57, ho57⟩
        · omega
        · have e57 : 2 * (173876 + 209952 * q) = (347752 + 419904 * q) := by omega
          rw [e57] at he57
          rw [within] at he57
          rcases he57 with hh58 | he58 | ⟨v58, eq58, ho58⟩
          · omega
          · have e58 : 2 * (347752 + 419904 * q) = (695504 + 839808 * q) := by omega
            rw [e58] at he58
            rw [within] at he58
            omega
          · omega
        · have o57 : v57 = (115917 + 139968 * q) := by omega
          subst v57
          try rw [within] at ho57
          rcases ho57 with hh59 | he59 | ⟨v59, eq59, ho59⟩
          · omega
          · have e59 : 2 * (115917 + 139968 * q) = (231834 + 279936 * q) := by omega
            rw [e59] at he59
            rw [within] at he59
            omega
          · omega
      · omega
    · have o55 : v55 = (28979 + 34992 * q) := by omega
      subst v55
      try rw [within] at ho55
      rcases ho55 with hh60 | he60 | ⟨v60, eq60, ho60⟩
      · omega
      · have e60 : 2 * (28979 + 34992 * q) = (57958 + 69984 * q) := by omega
        rw [e60] at he60
        rw [within] at he60
        rcases he60 with hh61 | he61 | ⟨v61, eq61, ho61⟩
        · omega
        · have e61 : 2 * (57958 + 69984 * q) = (115916 + 139968 * q) := by omega
          rw [e61] at he61
          rw [within] at he61
          rcases he61 with hh62 | he62 | ⟨v62, eq62, ho62⟩
          · omega
          · have e62 : 2 * (115916 + 139968 * q) = (231832 + 279936 * q) := by omega
            rw [e62] at he62
            rw [within] at he62
            omega
          · have o62 : v62 = (77277 + 93312 * q) := by omega
            subst v62
            try rw [within] at ho62
            omega
        · omega
      · have o60 : v60 = (19319 + 23328 * q) := by omega
        subst v60
        try rw [within] at ho60
        rcases ho60 with hh63 | he63 | ⟨v63, eq63, ho63⟩
        · omega
        · have e63 : 2 * (19319 + 23328 * q) = (38638 + 46656 * q) := by omega
          rw [e63] at he63
          rw [within] at he63
          rcases he63 with hh64 | he64 | ⟨v64, eq64, ho64⟩
          · omega
          · have e64 : 2 * (38638 + 46656 * q) = (77276 + 93312 * q) := by omega
            rw [e64] at he64
            rw [within] at he64
            omega
          · omega
        · have o63 : v63 = (12879 + 15552 * q) := by omega
          subst v63
          try rw [within] at ho63
          rcases ho63 with hh65 | he65 | ⟨v65, eq65, ho65⟩
          · omega
          · have e65 : 2 * (12879 + 15552 * q) = (25758 + 31104 * q) := by omega
            rw [e65] at he65
            rw [within] at he65
            omega
          · omega

theorem lower5 (q m : Nat) (h : within 5 (32602 + 39366 * q) m) : (12879 + 15552 * q) ≤ m := by
  rw [within] at h
  rcases h with hh66 | he66 | ⟨v66, eq66, ho66⟩
  · omega
  · have e66 : 2 * (32602 + 39366 * q) = (65204 + 78732 * q) := by omega
    rw [e66] at he66
    rw [within] at he66
    rcases he66 with hh67 | he67 | ⟨v67, eq67, ho67⟩
    · omega
    · have e67 : 2 * (65204 + 78732 * q) = (130408 + 157464 * q) := by omega
      rw [e67] at he67
      rw [within] at he67
      rcases he67 with hh68 | he68 | ⟨v68, eq68, ho68⟩
      · omega
      · have e68 : 2 * (130408 + 157464 * q) = (260816 + 314928 * q) := by omega
        rw [e68] at he68
        rw [within] at he68
        rcases he68 with hh69 | he69 | ⟨v69, eq69, ho69⟩
        · omega
        · have e69 : 2 * (260816 + 314928 * q) = (521632 + 629856 * q) := by omega
          rw [e69] at he69
          rw [within] at he69
          rcases he69 with hh70 | he70 | ⟨v70, eq70, ho70⟩
          · omega
          · have e70 : 2 * (521632 + 629856 * q) = (1043264 + 1259712 * q) := by omega
            rw [e70] at he70
            rw [within] at he70
            omega
          · omega
        · have o69 : v69 = (173877 + 209952 * q) := by omega
          subst v69
          try rw [within] at ho69
          rcases ho69 with hh71 | he71 | ⟨v71, eq71, ho71⟩
          · omega
          · have e71 : 2 * (173877 + 209952 * q) = (347754 + 419904 * q) := by omega
            rw [e71] at he71
            rw [within] at he71
            omega
          · omega
      · omega
    · have o67 : v67 = (43469 + 52488 * q) := by omega
      subst v67
      try rw [within] at ho67
      rcases ho67 with hh72 | he72 | ⟨v72, eq72, ho72⟩
      · omega
      · have e72 : 2 * (43469 + 52488 * q) = (86938 + 104976 * q) := by omega
        rw [e72] at he72
        rw [within] at he72
        rcases he72 with hh73 | he73 | ⟨v73, eq73, ho73⟩
        · omega
        · have e73 : 2 * (86938 + 104976 * q) = (173876 + 209952 * q) := by omega
          rw [e73] at he73
          rw [within] at he73
          rcases he73 with hh74 | he74 | ⟨v74, eq74, ho74⟩
          · omega
          · have e74 : 2 * (173876 + 209952 * q) = (347752 + 419904 * q) := by omega
            rw [e74] at he74
            rw [within] at he74
            omega
          · have o74 : v74 = (115917 + 139968 * q) := by omega
            subst v74
            try rw [within] at ho74
            omega
        · omega
      · have o72 : v72 = (28979 + 34992 * q) := by omega
        subst v72
        try rw [within] at ho72
        rcases ho72 with hh75 | he75 | ⟨v75, eq75, ho75⟩
        · omega
        · have e75 : 2 * (28979 + 34992 * q) = (57958 + 69984 * q) := by omega
          rw [e75] at he75
          rw [within] at he75
          rcases he75 with hh76 | he76 | ⟨v76, eq76, ho76⟩
          · omega
          · have e76 : 2 * (57958 + 69984 * q) = (115916 + 139968 * q) := by omega
            rw [e76] at he76
            rw [within] at he76
            omega
          · omega
        · have o75 : v75 = (19319 + 23328 * q) := by omega
          subst v75
          try rw [within] at ho75
          rcases ho75 with hh77 | he77 | ⟨v77, eq77, ho77⟩
          · omega
          · have e77 : 2 * (19319 + 23328 * q) = (38638 + 46656 * q) := by omega
            rw [e77] at he77
            rw [within] at he77
            omega
          · have o77 : v77 = (12879 + 15552 * q) := by omega
            subst v77
            try rw [within] at ho77
            omega
  · omega

theorem not_depth_five (q m i j : Nat) (hi : i ≤ 5) (hj : j ≤ 5)
    (hm : m < (12879 + 15552 * q))
    (eq : iter i (12879 + 15552 * q) = iter j m) : False := by
  have a0 : step (12879 + 15552 * q) = (19319 + 23328 * q) := by
    unfold step
    split <;> omega
  have a1 : step (19319 + 23328 * q) = (28979 + 34992 * q) := by
    unfold step
    split <;> omega
  have a2 : step (28979 + 34992 * q) = (43469 + 52488 * q) := by
    unfold step
    split <;> omega
  have a3 : step (43469 + 52488 * q) = (65204 + 78732 * q) := by
    unfold step
    split <;> omega
  have a4 : step (65204 + 78732 * q) = (32602 + 39366 * q) := by
    unfold step
    split <;> omega
  have a5 : step (32602 + 39366 * q) = (16301 + 19683 * q) := by
    unfold step
    split <;> omega
  have h := within_iter 5 j m hj
  rw [← eq] at h
  have cases_i : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases cases_i with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [iter] at h
    have hb := lower0 q m h
    omega
  · simp only [iter,a0] at h
    have hb := lower1 q m h
    omega
  · simp only [iter,a0,a1] at h
    have hb := lower2 q m h
    omega
  · simp only [iter,a0,a1,a2] at h
    have hb := lower3 q m h
    omega
  · simp only [iter,a0,a1,a2,a3] at h
    have hb := lower4 q m h
    omega
  · simp only [iter,a0,a1,a2,a3,a4] at h
    have hb := lower5 q m h
    omega

theorem depth_six (q : Nat) :
    0 < (6439 + 7776 * q) ∧ (6439 + 7776 * q) < (12879 + 15552 * q) ∧
    iter 6 (12879 + 15552 * q) = iter 5 (6439 + 7776 * q) ∧
    (12879 + 15552 * q) < iter 6 (12879 + 15552 * q) := by
  have a0 : step (12879 + 15552 * q) = (19319 + 23328 * q) := by
    unfold step
    split <;> omega
  have a1 : step (19319 + 23328 * q) = (28979 + 34992 * q) := by
    unfold step
    split <;> omega
  have a2 : step (28979 + 34992 * q) = (43469 + 52488 * q) := by
    unfold step
    split <;> omega
  have a3 : step (43469 + 52488 * q) = (65204 + 78732 * q) := by
    unfold step
    split <;> omega
  have a4 : step (65204 + 78732 * q) = (32602 + 39366 * q) := by
    unfold step
    split <;> omega
  have a5 : step (32602 + 39366 * q) = (16301 + 19683 * q) := by
    unfold step
    split <;> omega
  have b0 : step (6439 + 7776 * q) = (9659 + 11664 * q) := by
    unfold step
    split <;> omega
  have b1 : step (9659 + 11664 * q) = (14489 + 17496 * q) := by
    unfold step
    split <;> omega
  have b2 : step (14489 + 17496 * q) = (21734 + 26244 * q) := by
    unfold step
    split <;> omega
  have b3 : step (21734 + 26244 * q) = (10867 + 13122 * q) := by
    unfold step
    split <;> omega
  have b4 : step (10867 + 13122 * q) = (16301 + 19683 * q) := by
    unfold step
    split <;> omega
  simp only [iter, a0,a1,a2,a3,a4,a5, b0,b1,b2,b3,b4]
  exact ⟨by omega, by omega, trivial, by omega⟩

#print axioms not_depth_five
#print axioms depth_six
end CollatzAtlasDepth
