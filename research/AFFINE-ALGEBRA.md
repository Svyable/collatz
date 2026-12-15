# Compositional affine bridges

Base: merged affine atlas #56 at e3e2f2794c6abe6c3a9044d9f519f990bf8b9b17. Candidate Lean module, CI required. The proof pattern is an affine reparametrization of an already certified escape certificate. No claim of novelty in the literature or strict improvement over other branches.

Definitions: UniformMeet carries two common clocks for every parameter. Substitution t→u+vt preserves this property; reversal and composition preserve it. Smaller is precisely strict pointwise inequality for natural affine rays (strict intercept, weak slope). Contract pairs the two. An expanding first bridge is allowed if the final representative is smaller than the original root. In particular, one may reuse certificates under changes of parameter without fresh trajectory search. The paired-profile rank adapter separately requires admission and original-rank payment of the smaller index; it does not infer sparse membership from a numerical comparison.

## Concrete exact-arithmetic experiment

Of 432 lifts of the existing 54 mod-1536 survivors to modulus 12288, six hit an atlas row after exactly three shortcut steps and have a smaller final representative. The reused row is parameterized by u+9t. The rows below were computed by integer coefficient arithmetic, not numerical sampling. The independent replay reads the actual atlas source; the committed replay awaits CI.

| root intercept | reused atlas row | u | final intercept |
|---:|---:|---:|---:|
| 283 | 319 | 0 | 239 |
| 795 | 895 | 0 | 671 |
| 2331 | 1087 | 1 | 1967 |
| 4891 | 895 | 3 | 4127 |
| 6427 | 1087 | 4 | 5423 |
| 8475 | 319 | 6 | 7151 |

Every root has slope 12288 and every final ray has slope 10368. For example T^3(283+12288t)=319+13824t; the certified row 319 gives the smaller ray 239+10368t. The shared meeting is larger than the input, so composition is not direct numerical descent. The candidate exact equivalence collatz_iff_composed_frontier removes these six classes from the previous frontier, leaving 426 mod-12288 classes. This is a refinement relative to #56 only, not a claim that a separate direct search would miss them.

## Pyramid → bridge → clone

Certified source: #56 trace_sound, valid_escape, atlas_checks, frontier equivalence. Proposed target bridges: fixed-clock transitivity, affine substitution, contract criterion, paired profile transport and six composed instances. The target certificates inherit proof plans and exact source data, not certified status until the target kernel and axiom checks pass. Upstream Residual11 admission, original rank and StepOn equivalence are not supplied by this module. Next gap: common-refinement matching for two independently parameterized rays via exact Diophantine alignment, then an actual rank-paid residual witness.
