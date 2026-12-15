# Delayed contraction after the one-halving exit

Paper theorem with Lean candidates pending kernel replay. No global termination, residual exhaustion, or novelty claim. Canonical AGENTS.md blob 6f3b9eab03dd442afa5014603b950a9f7841450e. Exact target is Collatz/Engine.lean's collatzConjecture. Engine ledger blob 7923233142c6a914597028d2c8bfda0a182c0dca; P1 blob 3abe713743fd670b366387369bed4894cf5acdce. Use only this repository's independently verified P1 recursion_step/adapter. Active #32 covers dyadic coalescence and other inverse families; this attacks the actual even-valuation exit with arbitrary delay. No change to the original engine or upstream work.

## Exact target of this cycle

For every r>=2, a>=1, K>=1 there exists an infinite arithmetic progression of odd w>0 for which u=(4^a*w+1)/3^(r-1) is positive odd, n=2^r*u-1 has a one-halving initial climb, and its even-valuation exit y=2*3^a*w+1 undergoes K consecutive recursive exit blocks with climb 2, one halving and twin valuation 2, then r+K OOEE blocks that reach a positive number less than n. In particular K need not be bounded independently of the parameters. This is a family theorem, not a claim that every exit enters one of the cylinders.

Backward skeleton: original smaller positive representative <- compensated suffix <- legal block run <- exact simultaneous CRT constraints; first collapse and exit bound from P1 and arithmetic. Remaining gap is coverage of ALL surviving exits, not legality or size within these families.

## Proof

Use shortcut T. For x=8t+3, OOE gives G(x)=(9x+5)/8=9t+4, with 2G(x)<=3x. For x=16t+3, OOEE gives H(x)=(9x+5)/16=9t+2, with 3H(x)<=2x. These follow by the explicit affine steps. The two affine fixed points are -5 and 5/7 respectively.

Put L=r+K and M=8^K*16^L. Require 7*9^K*(y+5)=40*8^K mod M. The coefficient 7*9^K is odd, so y+5 is congruent to a unique even residue c modulo M, divisible by 8^K. Equivalently require w=(c-6)/2 * inverse(3^a) mod M/2. Also require w=-inverse(4^a) mod 3^(r-1). The moduli M/2 and 3^(r-1) are coprime, so CRT gives one infinite progression of w, step (M/2)*3^(r-1). For K>=1, c is divisible by 8, and w is odd. Thus u is odd, the twin valuation is exactly 2a, and 3^r*u-1=3*4^a*w+2 has valuation 1. The verified P1 recursion identity gives T^(r+2a-1)(n)=y.

Write y+5=8^K*d. Then 7*9^K*d=40 mod 16^L, so d=8 mod16. Inductively y_j+5=9^j*8^(K-j)*d. For j<K the right side is divisible by 64, hence y_j=59 mod64, and the OOE block is legal. Moreover y_j=4v-1 with v odd and 3v-1=4 mod8, i.e. twin valuation exactly 2, so these are genuine repeated P1 recursive exits. At j=K, z+5=9^K*d and 7z=5 mod16^L. If 7x=5+16^l*e with l>=1, then x=3 mod16 and 7H(x)=5+9*16^(l-1)*e. By induction all L contracting blocks are legal, and their final x is positive.

Repeated block bounds give 2^K*z<=3^K*y and 3^(r+K)*x<=2^(r+K)*z. Cancel positive 2^K*3^K to obtain 3^r*x<=2^r*y. Since a>=1, 4*3^a<=3*4^a; hence 2y=4*3^a*w+2<=3*(4^a*w+1)=3^r*u. Thus 2x<=2^r*u=n+1. As n>=3, x<n. This is a smaller orbit witness after r+2a-1+3K+4(r+K) shortcut steps; no induction assumption about recursive F termination was used. Positive x follows from the exact shrinking-block identity.

## Evidence and boundaries

Executed exact BigInt replay in this cycle for r=2..12, a=1..10, K=1..12, t=0..2: 3960 passing cases, including every prefix residue and actual descent. The committed Python replay independently implements the same construction; its execution is required in CI. Example (2,1,1): w=40223+49152t, at t=0 n=214523 -> y=241339 -> z=271507 -> x=48323, total 18 shortcut steps.

Lean module Collatz/OneHalvingDelayed.lean proposes uniform block, repetition, compensation, smaller-origin and actual P1 adapter theorems. CRT existence and the exact prefix valuation proof are paper proofs, not part of the new Lean declarations. Local Lean unavailable; no local mathlib source search or axiom check possible. Require warning-free build, explicit replay, and audit of all seven exported theorems. The family density within a fixed r,a slice decreases exponentially with K; there is no claim that it covers the full even-exit residual. Arbitrarily long delay alone is therefore not an obstruction to smaller-orbit descent, but arbitrary delay is not the same as universal termination. Next: characterize the complement of these cylinders and identify new block words that force an eventual compensated run, rather than simply raising bounded search depth.
