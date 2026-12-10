# Direct Profile214 affine coalescence: depth 18

Status: exact integer-arithmetic search, **not independently Lean-certified**. Companion to PR #4 (depth-12 direct search) and PR #5 (upstream audit). Do not infer novelty relative to upstream or coverage of its sparse residual.

For the shortcut map T(n)=n/2 for even n, (3n+1)/2 for odd n, compare the rays 10+144k and 89+1296k. If k=r+2^d t and the coefficient of t is even, parity is constant and the next affine form is exact. If both traces reach the identical affine form, the meeting holds for every t >= 0 in that cylinder. Prune descendants of successful cylinders to count each residue once. Unlike the conditional adjacent comparison, these direct meetings need no smaller-parent hypothesis.

| Depth | Disjoint cylinders | Covered residues | Total residues |
|---:|---:|---:|---:|
| 12 | 2 | 3 | 4096 |
| 14 | 17 | 30 | 16384 |
| 16 | 123 | 259 | 65536 |
| 18 | 653 | 1730 | 262144 |

At depth 18 the covered fraction of the unrestricted k parameter is about 0.660%. It is not a bound on the fraction of Residual11 covered. Other proof methods may cover different cylinders. No extrapolation to all k.

Example new cylinder: k=1076+8192t; both starts have the same affine image 7757+59049t after 17 shortcut steps. The script generates the parity-constant trace and finds exact equality of its coefficients; the Lean proof remains to be checked.

Reproduce: `python3 scripts/profile214_direct_sweep.py --depth 18 --rows > /tmp/profile214-direct.json`. The depth-12 counts reproduce PR #4. Next steps: formalize the direct certificates with the canonical shortcut map, check exact intersection with pinned upstream S and Residual11, and only then determine whether the combined residual is reduced. The full conjecture remains open.
