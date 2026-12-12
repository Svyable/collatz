# Kernel replay of the 123 depth-16 Profile214 rows

## Exact scope

For the ordinary shortcut map T (even n ↦ n/2; odd n ↦ (3n+1)/2), define the original Profile214 pair b(k)=10+144k and c(k)=89+1296k. A row (d,r,t) states that T^t b(k)=T^t c(k) for **every** k=r+2^d x, x≥0. These are direct orbit identities without any sparse-rank payment or smaller-parent premise. They prove the Profile214 comparison on their indicated progressions, not the universal comparison.

The depth-14 comparator is the original-pair search in [Profile214Bridge on #8](https://github.com/Svyable/collatz/pull/8), not the adjacent-integer search. Reproduced: 17 prefix-free affine rows, 30/16,384 residues. Extending dyadic depth to 16 produced 123 disjoint rows, **106 additional against that baseline** (33 at depth 15 and 73 at depth 16), making 259/65,536 residues, about 0.3952%. The same depth-16 census already appears in [the repository's depth-18 report](../../PROFILE214-DIRECT-DEPTH18.md). The contribution here is kernel replay for those 123 rows, not additional coverage over main. This census was not cross-deduplicated against every other PR. No positive lower bound on the additional coverage of the *actual Residual11* is claimed; that requires a separate pinned filter and a proof of how these rows enter it.

The file CollatzBridges.lean contains all 123 exact, unconditional row theorems, plus collatz_of_smaller_orbit: a verified base range and a smaller positive orbit meeting for every remaining positive n imply all positive starts reach 1. Compared with a single-orbit descent witness, this permits meeting far above both starts. For an arbitrary invariant predicate under Principia's StepOn, a smaller representative still requires a valid rank payment or other certified label transport; ordinary smaller size alone is not a substitute for this hypothesis.

## Why more independent clocks cannot help this particular search

On any dyadic progression with fixed parity words, the two slopes after i and j shortcut steps are 144·2^d·3^u/2^i and 1296·2^d·3^v/2^j, with u,v the corresponding odd-step counts. Equality at every natural parameter forces equal slopes. Unique prime factorization then forces i=j and u=v+2. Thus same-clock testing is complete for **full affine equalities on a progression with fixed parity words**. This does not restrict individual numerical meetings, comparisons on other initial pairs, or proofs allowing a different parity word on different parameters. It explains why an unequal-clock search alone cannot be a leap on this exact family.

## A small spec for measuring proofs

Fix the presentation first: nodes are dyadic cells and witnesses are two fixed shortcut words with a common affine endpoint. Remove redundant common tails by retaining the first equality; remove inherited certificates by recording the first successful cell and skipping its descendants. Cells in the resulting prefix-free cover are disjoint. Give a certificate the cost t (steps per arm) and weight 2^-d (dyadic mass). At depth D define the finite Dirichlet sum Z_D(s)=sum_{certificates} 2^-d t^-s. This is not a dynamical zeta and is not presentation-independent. Here the exact scaled masses at D=16 are:

| steps per arm | mass numerator (denominator 65536) |
|---:|---:|
| 15 | 32 |
| 16 | 16 |
| 17 | 24 |
| 18 | 48 |
| 19 | 66 |
| 20 | 73 |

Z_D(0) records coverage of this finite search, not probability of Collatz or size of Residual11. The finite sum is entire and has no poles. There is no reason to identify its complex zeros with uncovered cells; the uncovered cells are explicit in the prefix tree. This makes the analogy falsifiable. Proof-theoretic ordinals calibrate strength relative to an ordinal analysis; one ordinal is not a list of everything a theory proves. And the metric here lives on explicit certificate syntax, not Lean propositions, whose proofs are proof-irrelevant.

## Replay

Run Lean 4.35.0-rc2 with -DwarningAsError=true on CollatzBridges.lean. No mathlib, native_decide or sorry. The generic bridge's induction and all affine replay rows are kernel-checked. An independent BigInt implementation checked 4,770 affine steps, exact first equalities and pairwise disjointness. The search driver in profile214-bridge-census.mjs reproduces the reported prefix counts.

