# Scale-localized gate rigidity and a contractive multiplication-gate basis

2026-12-10. Independent follow-up to f9d9d7927931067de2691d9ba31610e1c7c7a4cc on PR #26. Uses the written quantitative inverse-shadowing theorem in DEFECT-RIGIDITY-QUANTITATIVE.md and midpoint/ray identities in DEFECT-SPARSE-GATE-ENERGY.md. All new universal claims below have elementary written proofs; finite exact arithmetic was replayed locally. NOT Lean-certified, not a priority claim, not a proof of Collatz. No engine or release artifacts changed.

## 1. Spec and result

Let T be the shortcut Collatz map on positive integers, p any invariant binary label, and d(n)=p(n) XOR p(n+1). Define V_k as the count of nonzero boundary edges for 2^k <= n < 2^(k+1). The earlier exact birth recurrence gives V_k=2 sum_{1<=n<2^k} beta(n), where beta(n)=F(n)(1-d(n)), F(n)=p(n) XOR p(2n+1). The predecessor's quantitative rigidity theorem gives limsup V_k/k >= 1/14 for any nonconstant label.

Write E(z)=p(z) XOR p(6z+1), ell(z)=1+floor(log2 z). For z=2 mod 3, put R(z)=v3(4z+1), mstar(z)=2^R(z)*(4z+1)/3^R(z)-1, J(z)=v3(mstar(z)), c(z)=1+v2(z)+R(z)+J(z).

Define the finite cumulative gate mass

    M(L) = sum_{2<=z<2^L, z=2 mod 3} c(z) E(z).

Bits in these sums are ordinary integers. The new finite-scale inequality, for every integer k>=0, is

    V_k <= 8 M(ceil(8k/5)).                              (1)

Consequently every nonconstant invariant label satisfies

    limsup_{L -> infinity} M(L)/L >= 5/896.              (2)

In particular, M(L)=o(L) on the actual termination label suffices for full Collatz. The assertion also follows from an eventual bound M(L)<=c0*L for any c0<5/896. Neither bound is proved for the termination label. This reduction retains cycles and escape through the termination predicate. The improved criterion is weaker as a sparsity hypothesis than finite harmonic gate energy, not a claim that it has lower proof complexity.

## 2. Localize all odd-source charges

For an odd n, write n+1=2^r*u with u odd. Its first r shortcut steps end at y=3^r*u-1. The predecessor proves F(n)=0 if y=2 mod 4 and F(n)=E(z) otherwise, with z=y/4=2 mod 3. The inverse fibre has exactly R(z) odd members, indexed by 1<=r<=R(z). At most one member is divisible by 3: mstar(z) at r=R(z).

If n<2^k and F(n) transports to a gate, then

    z^5 < 3^(5r)*u^5 / 4^5 <= 2^(8r)*u^8 <= (n+1)^8 <= 2^(8k),

using 3^5=243<256=2^8 and u>=1. Therefore z<2^(8k/5). Since beta(n)<=F(n), the sum of all odd births below 2^k is at most the sum of R(z)E(z) over gates z<2^(8k/5). No gate above the indicated scale can be charged by an odd birth.

## 3. Localize every even-source ray charge

Use the predecessor's notation: u is odd and coprime to 3; m=3^s*u; b_j=p(u) XOR p(3^j*u), b_0=0; h_j=F(3^j*u); e_a=E(2^a*m). A birth at n=2^(a+2)*m is a positive transition of e_a, with e_{-1}=0; even n with v2(n)=1 never gives a birth. The exact ray identities are

    e_(2t)   = b_s XOR b_(s+t+1) XOR h_(s+t+1),
    e_(2t+1) = b_s XOR b_(s+t+1).

The target gate for j>=1 is z_j(u)=2^(2j-1)*u when u=1 mod 3, and z_j(u)=2^(2j-2)*u when u=2 mod 3. Write G_j=E(z_j(u)); then b_j<=G_j+h_j. These targets biject with z=2 mod 3.

The predecessor counts the contribution of the initial transition a=0 by b_s+b_(s+1)+h_(s+1); of an odd a=2t+1 by h_(s+t+1); and of a positive even a=2t+2 by b_(s+t+1)+b_(s+t+2)+h_(s+t+2). Over all s,a the multiplicities of b_j and h_j are at most 2j+1 and 2j respectively. These bounds remain valid on any finite subset. Substitute b_j<=G_j+h_j: the coefficients become 2j+1 for G_j, and 4j+1 for h_j.

New localization: for EVERY positive j actually appearing at a birth location n, both

    3^j*u <= n,
    2j-1 <= 2s+a+1

hold. Indeed at a=0 the largest j is s+1, so 3^j*u<=3*3^s*u<n. At a=2t+1, the largest j is s+t+1, and 3^(t+1)<=2^(2t+3). At a=2t+2, the largest j is s+t+2, and 3^(t+2)<=2^(2t+4). The exponent inequality follows directly in the three cases.

Thus h_j transports through an odd run starting at n'=3^j*u<=n, so section 2 bounds its gate size by 2^(8k/5) when n<2^k. If h_j is not identically zero, n' is divisible by 3 and is the unique divisible-by-3 fibre member mstar(z); then j=J(z). There is at most one pair (u,j), j>=1, contributing such an h_j at a given gate.

The chosen target z_j(u) is bounded by 2^(a+1)*4^s*u, and hence

    z_j(u)^5 <= 2^(5(a+1))*4^(5s)*u^5
              < 2^(8(a+2))*3^(8s)*u^8 = n^8,

using 4^5<3^8 and u>=1. It too is below 2^(8k/5). This localizes ALL charges; no infinite-series argument or truncation of an unbounded orbit is needed.

Sum the birth charges below 2^k. Each gate z receives odd charges at most R(z), direct G_j charges at most 2j+1<=v2(z)+3, and h_j charges at most (4J(z)+1)*[J(z)>=1]. The total coefficient is at most 4*c(z), as R(z)>=1 and v2(z),J(z)>=0. Therefore

    sum_{n<2^k} beta(n) <= 4 M(ceil(8k/5)).

Multiply by two to obtain (1), including the trivial k=0 case.

## 4. Consequences: sparsity without summability

For nonconstant p choose an unbounded sequence of k realizing the previous lower limsup of V_k/k. Put L_k=ceil(8k/5); then L_k/k -> 8/5. Inequality (1) gives

    limsup M(L)/L >= (1/8)*(5/8)*(1/14) = 5/896.

This is a lower bound on cumulative weighted gate failures, not a proven upper bound. It implies the new sufficient condition.

Finite harmonic energy G=sum c(z)E(z)/ell(z) implies M(L)=o(L): fix H, split the mass at ell(z)<=H, and use ell(z)<=L for all remaining terms below 2^L. Divide by L; the fixed finite part tends to zero and the tail is bounded by the tail of G. Let H tend to infinity.

The converse fails for general candidate exceptional sets, so the new sufficient hypothesis is genuinely less restrictive on allowed exceptions (not an assertion that such an exception set is realized by a Collatz label). Take

    e_j=j*ceil(log2(j+1)), z_j=18*2^e_j+5, j>=1.

These gates satisfy z_j=5 mod 18, v2(z_j)=0, R(z_j)=1, J(z_j)=0, c(z_j)=2. Their lengths are e_j+O(1), with e_j strictly increasing. The counting mass is o(L), since e_j/j tends to infinity; nevertheless the harmonic gate energy diverges by comparison with sum 1/(j log(j+1)). A proof that all failed gates are contained in this set would now suffice even though the full allowed exceptional set has divergent energy. This is an illustrative arithmetic set only.

## 5. Independent contractive multiplication-gate basis

The following is separate from the scale-localization proof and does not assume Principia's conditional theorem, quantitative rigidity, or any sparse energy hypothesis.

For any invariant p, define D3(m)=p(m) XOR p(3m) and D9(m)=p(m) XOR p(9m). A fixed algebraic identity at n=3 mod 4 is

    T(3*(2n+1))=9n+5=4*T^2(n).                         (3)

The two initial shortcut steps of n are odd, and 3*(2n+1) is odd. Hence p(n)=p(3*(2n+1)) without assuming any multiplication invariance.

For n>1 define the deterministic arithmetic descent S(n) by the following exhaustive cases.

| Case | S(n)=m | Exact comparison p(n) XOR p(m) |
| --- | --- | --- |
| n even | n/2 | 0 |
| n=1 mod 4 (odd) | (3n+1)/4 | 0 |
| n=3 mod 4, n=2 mod 3 | (2n-1)/3 | 0 |
| n=3 mod 4, n=0 mod 3 | n/3 | D3(m), with m=1 mod 4 |
| n=3 mod 4, n=1 mod 3 | (2n+1)/3 | D9(m), with m=5 mod 8 |

The first two comparisons are ordinary forward shortcut steps. In the third, m is positive odd with T(m)=n. In the fourth n=3m by definition and m=1 mod 4. In the fifth n=12t+7 and m=8t+5, so 9m=3*(2n+1) and (3) gives the claimed comparison. In every case 0<m<n and 4m<=3n+1. In particular S(n)-1<=3(n-1)/4, and the iteration S reaches 1 after at most floor(log_{4/3}(n-1))+1 steps.

Consequently the Collatz conjecture is equivalent to the following **two one-sided multiplication gates**, and only these two families are required:

    forall m=1 mod 4, Term(m) => Term(3m);
    forall m=5 mod 8, Term(m) => Term(9m).

Proof: if both hold, strong induction via S(n)<n proves Term(n) for every n>0, using the exact comparison in each row. Conversely full Collatz gives both. The same proof works for an arbitrary invariant binary label with equality rather than implication; if the two symmetric defects vanish, the label is constant. In particular global tripling invariance implies full Collatz, since it gives D9(m)=D3(m) XOR D3(3m)=0. The two residue-restricted comparisons above are sufficient without assuming global tripling invariance.

Define the price of the first gate as rho3(m)=3m and of the second as rho9(m)=(3m-1)/2. Each price is an actual positive integer with the label of the gate's upper endpoint. The price is greater than the source m. If n0 is the least nonterminating integer, the first three rows cannot occur; the remaining rows give a failed one-sided gate of price exactly n0. Conversely any such failed gate has nonterminating price. Thus the least nonterminating origin is exactly the least price of a failed one-sided gate, whenever either exists. This also yields a finite bounded implication: verifying both gate families at prices <=N suffices to prove Term(n) for all positive n<=N.

These are exact contraction certificates **in an augmented comparison system**, NOT actual orbit descent in cases four and five. They replace a long variable-length bridge by two simple multiplicative gate families, but proving their universal one-sided closure is still open. They do not replace the previous quantitative criterion or establish an upper bound on M. The value is a logarithmic-length deterministic contraction path, a precise gate rank, and a separate algebraic attack surface. Do not silently treat a multiplication by 3 or 9 as a Collatz move.

## 6. Reproduction and status

Executed locally with Python 3 (standard library), exact integers throughout. The tests below verify the finite localization inequalities, truncated arbitrary formal ray bits and the five arithmetic descent cases. They do not compute unknown nonconstant labels or prove the actual sparsity bound.

```python
from collections import Counter
from random import Random

def T(n): return (3*n+1)//2 if n&1 else n//2
def it(n,k):
    for _ in range(k): n=T(n)
    return n
def v(n,p):
    assert n>0
    r=0
    while n%p==0: n//=p; r+=1
    return r
def target(u,j): return u << (2*j-1 if u%3==1 else 2*j-2)
def gate_of_odd(n):
    r=v(n+1,2); y=3**r*((n+1)>>r)-1
    assert y==it(n,r)
    if y%4: return None
    z=y//4; R=v(4*z+1,3)
    assert z%3==2 and r<=R
    assert n==2**r*((4*z+1)//3**r)-1
    if n%3==0: assert r==R
    return z

N=100000
odd=0; rays=0; charges=0; nonzero=0
for n in range(1,N+1):
    k=n.bit_length()
    if n&1:
        z=gate_of_odd(n)
        if z is not None:
            assert z**5 < 1<<(8*k)
            odd+=1
        continue
    a0=v(n,2)
    if a0<2: continue
    a=a0-2; m=n>>a0; s=v(m,3); u=m//3**s
    assert u&1 and u%3!=0
    if a==0: js=(s,s+1)
    elif a&1: js=(s+(a-1)//2+1,)
    else: js=(s+a//2,s+a//2+1)
    for j in js:
        if j==0: continue
        z=target(u,j); n1=3**j*u
        assert n1<=n and z%3==2 and z**5 < 1<<(8*k)
        z1=gate_of_odd(n1)
        if z1 is not None:
            assert z1**5<1<<(8*k)
            R=v(4*z1+1,3)
            assert 2**R*((4*z1+1)//3**R)-1==n1
            assert v(n1,3)==j
            nonzero+=1
        charges+=1
    rays+=1
print('scale audit:',odd,rays,charges,nonzero)

rng=Random(20261210)
trials=1024
for _ in range(trials):
    u=rng.randrange(1,300,2)
    while u%3==0: u+=2
    k=rng.randrange(5,37); lim=1<<k
    b=[0]+[rng.randrange(2) for _ in range(k+2)]
    h=[0]+[rng.randrange(2) for _ in range(k+2)]
    G=[0]+[(b[j] if u%3==1 else b[j]^h[j]) for j in range(1,k+3)]
    cb=Counter(); ch=Counter(); births=0
    s=0
    while 4*3**s*u<lim:
        a=0; prev=0
        while (3**s*u)<<(a+2)<lim:
            j=s+a//2+1
            e=b[s]^b[j]^(h[j] if a%2==0 else 0)
            births+=int(e and not prev)
            if a==0:
                cb[s]+=1; cb[s+1]+=1; ch[s+1]+=1
            elif a&1: ch[j]+=1
            else:
                cb[j-1]+=1; cb[j]+=1; ch[j]+=1
            prev=e; a+=1
        s+=1
    assert births<=sum(cb[j]*b[j]+ch[j]*h[j] for j in set(cb)|set(ch))
    for j in set(cb)|set(ch):
        if j==0: continue
        assert cb[j]<=2*j+1 and ch[j]<=2*j
        assert target(u,j)**5 < 1<<(8*k)
        assert 3**j*u<lim
    assert births<=sum((2*j+1)*G[j]+(4*j+1)*h[j] for j in (set(cb)|set(ch)) if j)
print('truncated formal-ray audits:',trials)

counts=Counter()
for n in range(2,N+1):
    if n%2==0:
        m=n//2; assert T(n)==m; case='half'
    elif n%4==1:
        m=(3*n+1)//4; assert it(n,2)==m; case='ordinary descent'
    elif n%3==2:
        m=(2*n-1)//3; assert m%2 and T(m)==n; case='inverse descent'
    elif n%3==0:
        m=n//3; assert m%4==1 and 3*m==n; case='tripling gate'
    else:
        m=(2*n+1)//3
        assert m%8==5 and 9*m==3*(2*n+1)
        assert T(9*m)==4*it(n,2)
        case='ninefold gate'
    assert 0<m<n and 4*m<=3*n+1
    counts[case]+=1
print('contractive descent:',dict(counts))
```

Observed:

    scale audit: 25002 25000 33333 16669
    truncated formal-ray audits: 1024
    contractive descent: {'half': 50000, 'tripling gate': 8334, 'ordinary descent': 24999, 'ninefold gate': 8333, 'inverse descent': 8333}

Scale-audit columns are odd inputs transporting to a gate, even ray locations, index charges, and index charges whose h_j can transport to a gate (not observed failed gates). The counts are arithmetic, not evidence of nontermination or of a universal sparsity estimate. All assertions passed. Local lean/lake binaries were absent; no kernel verification or axiom audit. No external reduction asserted. Historical novelty unverified.

## 7. Next high-leverage task

For the scale route, derive a deterministic upper bound M(L)=o(L), or an eventual coefficient below 5/896, using actual arithmetic relations; do not extrapolate from finite certificates. For the contraction route, prove the one-sided multiplication gates with rank strictly below their respective prices or close whole residue cylinders symbolically. The two open routes may be combined using the exact ray identities, but neither the global tripling invariance nor the required energy estimate may be assumed. Formalize the fixed identity (3), descent and price theorem first; separately formalize the scale bounds and charge multiplicities before composing with certified rigidity. The research remains in an isolated PR.
