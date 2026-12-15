# Affine certificate atlas

Bridge: turn the exact coefficient search used in prior coalescence research into a generic verified certificate checker that feeds the now-merged basin-floor equivalence (#24, cf3401d). This is not a new theory of parity words or a historical priority claim; the contribution is a reusable Lean interface and a concrete strict refinement of that branch's mask.

A ray (a,b) denotes a+b*t for every natural t. If b is even its parity is fixed, and advance produces an exact next ray. A certificate contains two starts, independent clocks, and a common meeting ray. Validity is decidable by symbolic evaluation and strict base / weak slope comparison; its soundness is a universal EscapeRay, not merely a sampled claim.

Search: refine the 22 mod-384 classes to 88 mod-1536 classes. Follow every parity-constant forward prefix and explore legal inverse affine steps up to depth nine (including the even inverse and, when integral, odd inverse). Accept a strictly smaller positive intercept and no larger slope. Use deterministic minimum total clocks among the searched candidates. Exact arithmetic replay independently executed for these counts: 34 excluded classes, 54 remain, including 14 certificates with nonzero right clock. No completeness claim for the bounded search or the global residual. The 54 classes are 27, 31, 91, 103, 111, 127, 159, 231, 255, 283, 303, 327, 415, 423, 447, 495, 507, 511, 543, 559, 583, 603, 615, 639, 667, 679, 703, 751, 763, 795, 859, 871, 927, 1023, 1051, 1071, 1095, 1135, 1179, 1183, 1191, 1215, 1255, 1263, 1275, 1279, 1327, 1351, 1371, 1383, 1447, 1471, 1519, 1531.

Example: T^8(63+1536t)=T^6(47+1152t)=182+4374t, eliminating the entire input cylinder without requiring its forward orbit to fall below its start at the meeting point.

The formal target is collatz_iff_atlas_frontier. It retains the existing FrontierMask and removes precisely the finite Covered predicate using soundness, then invokes the earlier exact equivalence. Kernel certification pending. Standard axiom audit must pass; kernel decide only (not native_decide). No claim of sparse Residual11 shrink or full Collatz solution.

Next attack: generalize the checker to a common parameter domain with substitutions, and generate a proof-safe atlas refinement at adaptive rather than fixed modulus. Signed/profinite obstructions elsewhere forbid a uniform finite-clock solution; do not infer global coverage from a large finite atlas.
