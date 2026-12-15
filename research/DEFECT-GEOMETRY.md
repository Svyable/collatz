# Collatz defect geometry: invariant labels, affine gates, and dyadic rigidity

2026-12-10. Definition-first independent research. Written proofs and exact finite replay, NOT Lean-certified, not a novelty/priority claim, and not a proof of Collatz. No production engine imports, existing statements, or release artifacts changed. The external Principia source is pinned for comparison, not silently accepted as an engine dependency.

## 1. Specification and bridge objects

Let T(n)=n/2 for positive even n and (3n+1)/2 for odd n. Write x~y for intersection of forward orbits, at potentially unequal times. A label is p:N_{>0}->F2 invariant under T. Define
- pair defect D(a,b)=p(a)+p(b);
- boundary defect d(n)=D(n,n+1);
- interval defect I(a,b)=sum_{a<=i<b} d(i)=D(a,b), for 1<=a<=b.

All sums are in F2. For a universal certificate, D(a,b)=0 for every invariant label iff a~b: one direction is invariance, the other follows by choosing the indicator of the orbit-equivalence class of a. For the specific label p(n)=1 iff n reaches 1, constancy is equivalent to unrestricted Collatz. Nontermination includes both cycles and escape.

## 2. Exact presentation of the defect field

Every invariant label gives, for n>=1,

    d(1)=0,
    d(n)=d(2n)+d(2n+1),
    d(2n)=sum_{i=n}^{3n+1} d(i).

Proof: T(1)=2, p(2n)=p(n), p(2n+1)=p(3n+2). Telescoping gives the two identities.

Conversely, given ANY F2 sequence satisfying these three laws, fix p(1)=0 and define p(n)=sum_{1<=i<n}d(i). Then d is exactly its boundary defect. Put e(n)=p(2n)+p(n); e(1)=d(1)=0 and e(n+1)+e(n)=d(2n)+d(2n+1)+d(n)=0. Hence e(n)=0. The third law gives p(2n+1)+p(2n)=p(n)+p(3n+2), so p(2n+1)=p(3n+2) for n>=1. The remaining odd input 1 is covered by d(1)=0. Thus p is invariant. This is a bijection between normalized invariant labels and defect fields, not just necessary constraints.

Corollary: full Collatz iff the zero field is the sole solution of the three laws. A nonzero field would give a nonconstant invariant label, hence not every positive integer could reach 1. Conversely a counterexample gives a nonconstant termination indicator (shift by its value at 1 if needed).

## 3. An exact algebraic bridge between PP-0008 and Principia

Sources:
- PP-0008 one-halving affine bridge: https://github.com/Svyable/postprint/pull/12 (the bridge parameter z=2 mod 3, z~6z+1).
- Principia one-family conditional reduction, sync head 11eed2df36508618af4ec2a3df933af752e8d6d2: https://github.com/PrincipiaMathOrg/collatz-low-clocks/blob/11eed2df36508618af4ec2a3df933af752e8d6d2/Collatz/Community/Ledger/OneFamilyReduction.lean . Its explicit remaining gate is the comparison at b=10+144k; this note independently proves the arithmetic below, without assuming that external reduction or its axiom audit.
- Related normalization: https://github.com/PrincipiaMathOrg/collatz-low-clocks/blob/11eed2df36508618af4ec2a3df933af752e8d6d2/Collatz/Community/Ledger/OneFamilyNormalForm.lean .

Define affine operators A(z)=9z-1 and C(z)=9z+2, and define the anchored dilation defect E(z)=D(z,C(z)), and translation defect L_h(x)=D(x,x+h) for h>=0. A is dilation by 9 about 1/8 and C is dilation by 9 about -1/4. They preserve z=2 mod 3. T(6z+1)=C(z), so E is exactly the PP-0008 bridge defect.

For b=10+144k, k>=0, put z=2+27k. Four legal shortcut steps from b give z:
    10+144k -> 5+72k -> 8+108k -> 4+54k -> 2+27k.
Four legal shortcut steps from 9b-1 give A(A(z)):
    89+1296k -> 134+1944k -> 67+972k -> 101+1458k -> 152+2187k.
Every asserted parity follows from the constant and even slope at each input. A^2(z)=81z-10; C^2(z)=81z+20. Define Q(k)=D(b,9b-1). Exact identities:

    Q(k)=D(z,A^2(z))
        =E(z)+E(A(z))+L_3(A(z))+L_3(A^2(z))
        =E(z)+E(C(z))+L_30(A^2(z)).

Proof: insert the intermediate points C(z), A(z), C(A(z)) in the first telescoping expression, or C(z), C^2(z) in the second. The translation lengths are exactly 3, 3 and 30 respectively. No rank inequality is implicit; no term is asserted zero merely because an endpoint is in a related residue class.

This puts both research tracks in one exact algebra of affine defects. A usable induction certificate must express the target as a sum of genuinely established defects or strictly lower-ranked gates. A large translation term is not automatically a small proof obligation. In particular, knowing E(z)=0 for one z does not close Q(k). These identities expose the precise translation defect left over.

## 4. Defect geometry on the dyadic circle

Define X=Z[1/2]_{>0}/(x~2^j x, j integer), identified with the dyadic rationals in [1,2) and with their log_2 coordinates modulo 1. This is a quotient by scaling, NOT the 2-adic integers and NOT the Collatz equivalence relation. Each invariant label descends to X: for x=n/2^k set p_X(x)=p(n), and independence of the representation and scaling follows from p(2n)=p(n).

For k>=0 let V_k=sum_{n=2^k}^{2^(k+1)-1} [d(n)!=0], an ordinary integer count, not an F2 sum. This is the number of changes of label on the level-k dyadic grid around the circle. Subdivision gives V_{k+1}>=V_k; every nonzero parent has at least one nonzero child. The following geometric rigidity result is stronger than monotonicity.

### Lemma: every individual orbit-equivalence class is dense in X

Take any positive root m. Divide out its powers of 2 to get odd m0; if 3 divides m0 replace it by T(m0), which is not divisible by 3. The resulting n is in the same orbit class and 3 does not divide n.

For any integer E>=2 and any positive y coprime to 3, choose e>=E with 2^e y congruent to 4 or 7 mod 9. Such e occurs among E,...,E+5 because 2 generates the six units mod 9. Then x=(2^e y-1)/3 is positive odd, not divisible by 3, and T^e(x)=y. Indeed the odd shortcut gives 2^(e-1)y followed by e-1 halvings. Repeat this construction a times from n, with e_i>=E. Write K_i=sum_{j<=i}e_j and x_0=n. Direct substitution gives

    x_a/2^K_a = n/3^a - sum_{i=1}^a 1/(3^(a-i+1)*2^K_i).

The positive error is smaller than 2^(-E), by summing a geometric series. For any fixed a, taking E arbitrarily large puts normalized points from the orbit class arbitrarily close (in the logarithmic circle) to log_2(n)-a log_2(3) mod 1. Since log_2(3) is irrational (otherwise a positive power of 2 equals a positive power of 3), these centers are dense by the elementary irrational rotation theorem. Every nonempty open arc therefore contains a normalized integer in the orbit class of m. No Collatz convergence hypothesis was used.

### Theorem: a nonconstant invariant label has unbounded local variation on EVERY open interval

Suppose p takes both values. By the preceding lemma, every open interval of the circle contains dyadic points of both labels. Given any positive M, choose M+1 ordered, disjoint subintervals within the interval and pick dyadic points with alternating labels. All selected points belong to some common level-k grid, and retain their labels at every finer level. Between successive selected points at least one boundary defect is nonzero. Hence the number of nonzero boundary defects inside the given interval is at least M at every sufficiently fine level. In particular V_k tends to infinity.

Consequences, each equivalent to Collatz when p is the termination indicator:
1. There exists a nonempty open interval of dyadic mantissas on which p is constant.
2. There exists a nonempty open interval on which the grid variation is bounded uniformly in k.
3. The total grid variation V_k is bounded uniformly in k.
4. p_X has a continuity point (relative to its dyadic domain and the discrete topology on F2).

Proof: the theorem excludes every one of these in the nonconstant case (continuity at a point into a discrete space supplies a relative open neighborhood of constancy). Constancy gives all four. For arbitrary invariant labels, the same theorem says that each is either constant or locally has arbitrarily many alternating labels at arbitrarily fine scales. This is not a statement about natural density, Lebesgue-measurable extensions, or countable additivity of an F2 measure.

## 5. Missing lemmas, not a solution

The actual new rigidity target is to derive bounded local variation (or one monochromatic dyadic interval) for the termination label from the binary/ternary field laws, optionally using the existing conditional gate identities. This is a sufficient condition and exactly equivalent to Collatz, not something proved here. Local regularity cannot be assumed from computability or from density-one results. The density lemma shows that both labels, if they coexist, are dense; it does NOT show there is only one label.

Another attack: formalize the interval-defect representation over F2 and certify a sound ranked rewrite system for the Q and E gates. The translation terms above are concrete residual targets. Compare every proposed rank with Principia's actual sparse rank; do not equate ordinary smaller starting integer with smaller external parent. A finite F2 relation proof is equivalent to a finite walk in the graph whose edges are the permitted comparisons: formal sums alone do not bypass the orbit-meeting problem. Seek uniform families of relations or a rigidity estimate, not a larger bounded search.

Lean dependency order: invariant labels and telescoping; exact field presentation; affine gate identities; inverse construction; irrational rotation and local variation; equivalence to full conjecture. Keep these separate from the engine until kernel and axiom gates pass. No novelty claim, exhaustive literature review or external theorem certification. The engine's AGENTS.md was not accessible (404); README and ENGINE rules were read and this research is isolated on a PR-only branch.

## 6. Executed exact replay (Python 3)

The following symbolic XOR checks use sets of endpoints (formal basis vectors), not observed agreement of terminating labels. The inverse checks use exact fractions. These finite replays corroborate arithmetic, not the density or rigidity theorem.

```python
from fractions import Fraction

def T(n): return (3*n+1)//2 if n%2 else n//2

def it(n,k):
    for _ in range(k): n=T(n)
    return n

def edge(a,b): return {a,b} if a!=b else set()
def A(z): return 9*z-1
def C(z): return 9*z+2

for n in range(1,4097):
    assert edge(2*n,2*n+1)^edge(2*n+1,2*n+2)^edge(n,n+1)==edge(2*n,n)^edge(2*n+2,n+1)
    assert edge(2*n,2*n+1)^edge(n,3*n+2)==edge(2*n,n)^edge(2*n+1,3*n+2)
for k in range(4096):
    b=10+144*k; z=2+27*k; y=A(A(z))
    assert it(b,4)==z and it(9*b-1,4)==y
    assert T(6*z+1)==C(z)
    assert edge(z,y)==edge(z,C(z))^edge(A(z),C(A(z)))^edge(A(z),C(z))^edge(y,C(A(z)))
    assert edge(z,y)==edge(z,C(z))^edge(C(z),C(C(z)))^edge(y,C(C(z)))
    assert C(C(z))-y==30
count=0
for root in range(1,201):
    n=root
    while n%2==0: n//=2
    if n%3==0: n=T(n)
    assert n%3!=0
    m=n; K=0
    for a in range(1,13):
        e=next(e for e in range(20,26) if pow(2,e,9)*m%9 in (4,7))
        x=(2**e*m-1)//3
        assert x>0 and x%2==1 and x%3!=0 and it(x,e)==m
        K+=e; m=x
        assert 0<Fraction(n,3**a)-Fraction(m,2**K)<Fraction(1,2**20)
        count+=1
print('symbolic rows',4096*2,'gate rows',4096,'inverse steps',count)
```

Observed output: symbolic rows 8192 gate rows 4096 inverse steps 2400. Local lean/lake unavailable. No Lean build or axiom audit for this note; no changes to engine theorem status.
