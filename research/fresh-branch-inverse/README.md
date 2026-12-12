# Inverse spray: a divisibility gate for long odd tails

Use the shortcut Collatz map and a one-halving opening: \(n=2^ru-1\) with \(r\ge2\), \(u>0\) odd and \(3^ru\equiv3\bmod4\). Let \(h=(3^ru-1)/2\) and \(p=T(h)=(3^{r+1}u-1)/4\). Then \(T^{r+2}(n)=p\), \(h\equiv1\bmod3\), \(p\equiv2\bmod3\), and \(h>n\). The zero-doubling odd inverse of \(p\) returns to \(h\). Its fresh odd ancestors along the doubling spine are
\[
 q_k=(2\cdot4^kp-1)/3=4^kh+(4^k-1)/3,\qquad k\ge1.
\]
This is the branch formula in [the exact-depth packet](https://github.com/Svyable/collatz/pull/36). Here we look beyond those seeds, independently of [the reversible P1 transport](https://github.com/Svyable/collatz/pull/40).

## Route 1: a bare odd tail has a sharp branch-index obstruction

For \(k\ge2\), \(q_k+1=2^{2k-1}3^r u-C\), where \(C=2(4^{k-1}-1)/3\). The lifting-the-exponent identity gives \(v_3(C)=v_3(k-1)\) (iterate cubing \(1\bmod3\)). If \(v_3(k-1)<r\), then \(q_k+1\) has that exact valuation, and a consecutive odd-inverse run has length at most \(v_3(k-1)\). Since the shifted value is multiplied by \(2/3\) each step, at any such endpoint the shifted value is at least \(4^k h/(k-1)>n+1\). **No pure odd-inverse tail can win on branches \(2\le k<1+3^r\)**, or on any other \(k\ge2\) not congruent to 1 modulo \(3^r\).

Conversely, if \(k\equiv1\bmod3^r\), \(k\ge2\), arbitrarily long odd-only tails are legal on explicit CRT progressions: cancel \(3^r\) from the congruence on \(q_k+1\) and solve for \(u\) using the odd-power-of-two coefficient and the independent one-halving condition modulo 4. Choose the tail long enough that its overall multiplier from \(n\) is at most one; the shift is negative, so it reaches below \(n\). This characterizes which fresh branches \(k\ge2\) support such a family, not which branch works for every \(u\).

## Route 2: one can compute exactly what an arbitrary fixed detour buys

Let a finite inverse detour after \(q_k\) have length \(\ell\), with \(d\) odd inverse letters. Keep the formula
\[
 3^d(x+1)=2^{\ell+2k-1}3^r u-C_w.
\]
Start at the same \(C\), \(d=0\). A doubling \(E\) replaces \(C_w\) by \(2C_w+3^d\); an odd inverse \(O\) replaces \(C_w\) by \(2C_w\) and raises \(d\) by one. A succeeding run of \(s\) odd inverses is possible on a one-halving CRT class **iff**
\[
                   3^{\min(r,d+s)}\mid C_w.
\]
Indeed the full final numerator is divisible by \(3^{d+s}\) precisely when the resulting linear congruence in \(u\) is solvable. Integrality at the end implies integrality at every earlier letter: backwards through \(E\) the numerator differs from twice the old numerator by \(3^d\); backwards through \(O\) it is twice the old numerator, while the required exponent drops by one. Once the inputs are integral, positivity and the required odd predecessor parity follow from the inverse maps. The independent \(u\bmod4\) restriction is then imposed by CRT. In particular the exact gate for arbitrarily long odd tails is \(3^r\mid C_w\). Their multiplier tends to zero, so a long enough suffix gives a smaller companion on the progression.

## Route 3: a detour beats the bare-branch barrier

For \(r=2,k=4\), the bare branch fails the valuation gate. Here \(C=42\); the two-letter detour \(OE\) changes it to \(171=9\cdot19\), clearing the gate. Appending 15 odds gives the exact family
\[
 T^4(48614395+76527504q)=T^{26}(42631167+67108864q)=82036793+129140163q
 \quad(q\ge0).
\]
The smaller source is positive and strictly smaller for the entire progression, while the larger source meets it above both starts. This is a genuine first-exit witness through the \(k=4\) branch, before the first possible new bare-branch index \(k=10\) at \(r=2\).

## Checks and scope

The finite spray used \(r=2,\ldots,6\), \(k=1,\ldots,5\), up to 18 odd inverses and up to two additional doublings after the initial branching. The replay computes legal parameter subprogressions by exact congruences. It records positive strict affine contractions only on source classes \(n\not\equiv2\bmod3\) with step divisible by 3; counts are qualified raw rows. Lean checks the two debt updates and the entire displayed progression with standard axioms. The general CRT gate and bare-branch obstruction are written proofs. No uniform depth, residual coverage, priority or Collatz solution is claimed. Next: for an arbitrary live \(u\), design a ranked detour that clears the gate and is legal on its own residue, rather than choosing \(u\) after the detour.
