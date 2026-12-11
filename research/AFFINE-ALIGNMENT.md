# Diophantine affine certificate alignment

Base: merged and certified #69, commit 432497ddd16ae1d0c7b6d7178863e48ca6c748df. Lean candidates pending target CI; no priority claim or Collatz solution.

For positive affine slopes b,d, the rays a+b*u and c+d*v intersect iff a≡c mod gcd(b,d). Use pinned Mathlib's generalized CRT (Mathlib/Data/Nat/ModEq.lean, 065356127b1dc0016f66b7283ce0ce2c4055aa55), then move the CRT representative above both intercepts by a multiple of lcm. Independent substitutions have canonical strides lcm(b,d)/b and lcm(b,d)/d. Equality of the two substituted rays is exactly an intercept match and a slope match. A meeting on each side and an explicit aligned interface give a new meeting; contraction needs the final coefficient inequalities separately.

## New strict refinement of the #69 mask
At modulus 12288, 426 classes remain. Refine by eight to 3408 classes modulo 98304. Exact coefficient search at six steps, with both canonical strides 8 and 81, finds 12 additional escape cylinders, leaving 3396. These are strict additions to the earlier mask, not a claim of novel coverage against other atlases.

| root | old atlas row | left offset | right offset | new root | smaller root |
|---:|---:|---:|---:|---:|---:|
| 4347 | 895 | 0 | 3 | 4347 | 4127 |
| 10567 | 1087 | 0 | 8 | 10567 | 10031 |
| 4347 | 1087 | 1 | 13 | 16635 | 15791 |
| 6471 | 895 | 2 | 25 | 31047 | 29471 |
| 8443 | 319 | 2 | 27 | 33019 | 31343 |
| 6471 | 1087 | 3 | 35 | 43335 | 41135 |
| 10567 | 319 | 4 | 49 | 59719 | 56687 |
| 4347 | 319 | 5 | 54 | 65787 | 62447 |
| 8443 | 895 | 5 | 57 | 69883 | 66335 |
| 8443 | 1087 | 6 | 67 | 82171 | 77999 |
| 6471 | 319 | 7 | 76 | 92487 | 87791 |
| 10567 | 895 | 7 | 79 | 96583 | 91679 |

Example: T^6(4347+12288s)=5503+15552s. Atlas row 895 has root 895+1536v and smaller ray 671+1152v. Set s=8t, v=3+81t. Both interfaces become 5503+124416t. The original input is 4347+98304t and the final representative is 4127+93312t; the latter is strictly smaller for every natural t.

The exact JS coefficient search and replay of all 12 identities ran in-session. The Python script reads actual atlas data and repeats the six-step alignment census; its execution is gated by CI. No claim of full search completeness beyond that stated scope. The generic CRT proof, composition, all 12 escape rays and final conjecture equivalence require 20 named Lean axiom audits. The source proof status does not automatically transfer to this module. No sparse Residual11 membership or rank transfer is asserted.

Next: align two profile-arm transports under a shared parameter and require the actual original sparse rank and admission hypotheses; do not infer them from ordinary contraction.
