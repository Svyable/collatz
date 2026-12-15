# Proof-space geometry: marginal coverage and representation obstructions

Research note only. No new Lean declarations, no new certified Residual11 exclusion, and no Collatz solution. Canonical gap-hunt standard: Svyable/formal-conjectures main AGENTS.md blob 6f3b9eab03dd442afa5014603b950a9f7841450e. Collatz main README blob df4a6cbb27400c07edfa75e764e62cfea3e16471. Repository-local AGENTS.md returned 404. Scope: existing repository work only; no external literature.

## Specification and frontier

The full target remains termination of every positive shortcut orbit (README and Collatz/Engine.lean). The source-pinned Profile214 path is recorded in merged #8, and the Residual11/StepOn equivalence has a separate verification gate in #5. We do not assume the latter certified. Backward dependencies: exact target -> valid residual reduction -> sound bridge/payment certificate -> membership of an actual surviving case -> proof of exhaustive residual removal. Current highest-value missing items are actual residual membership, rank-safe transport and cofinal coverage, not raw direct-affine census size. #18/#20 already develop rank-paid graph connectivity; do not duplicate it. #19 and #16 document bounded-clock obstructions, and #21-23 pursue descent payment.

## Definitions and structural laws (paper proofs)

Let U be a finite nonempty set of parameters and C a finite collection of sound certificates. Each certificate c has a domain D(c) subset U and a nonnegative integer cost d(c) (maximum meeting clock, including both endpoints). A certificate means an independently justified universal statement over its domain, not sampled success. Define tau_C(u) as the minimum of d(c) over certificates containing u, infinity if none. Define B_C = union D(c), R_C = U minus B_C. Primitive means minimum within the specified certificate system, not the absolute earliest numerical meeting. Padding a particular orbit meeting by a common tail increases both clocks, leaves its domain unchanged, and cannot improve the minimum if the original certificate is retained.

For any added family E, B_(C union E) is B_C union B_E by definition. Consequently |B_(C union E)|-|B_C|=|B_E intersect R_C| and the updated residual is R_C minus B_E. For nonempty residual the relative marginal yield is |B_E intersect R_C|/|R_C|; if empty use no ratio. For target subset V, use R_C intersect V as denominator instead of U. These identities follow by disjoint union and do not require independent certificates.

The proof-space spectrum h_C(n) counts parameters with tau_C(u)=n. Its polynomial P_C(q)=(sum_n h_C(n) q^n)/|U| for 0<q<=1 equals the proposed zeta-style transform Z_C(s)=P_C(exp(-s)). Its value at q=1 is coverage; derivatives in s at 0 give signed raw moments of finite depths, not moments of uncovered cases. Adding certificates lowers tau pointwise and hence raises Z for s>=0. On dyadic cylinders a uniform certificate at depth d lifts to 2^(D-d) classes at depth D>=d. Distinct prefix-free cylinders remain disjoint under refinement: any common descendant would imply congruence of one cylinder's residue modulo the smaller modulus, contradicting prefix freedom. Thus normalized coverage is invariant when merely refining the finite partition. Pointwise minima must be recomputed if additional certificates overlap; summing certificate counts is invalid.

## Obstruction: clock difference is a slope valuation

For shortcut T, a fixed parity word of length h with o odd steps acts affinely with slope 3^o/2^h, by multiplication of the per-step slopes. Suppose two affine endpoints have positive integral slopes A,B on the same unbounded parameter, and fixed parity words of lengths i,j with odd counts p,q meet identically. Comparing coefficients gives A*3^p*2^j=B*3^q*2^i. Taking v2 yields j-i=v2(B)-v2(A). Taking v3 gives p-q=v3(B)-v3(A). For any other prime l, v_l(A)=v_l(B) is necessary. Common affine reparameterization multiplies both slopes by the same positive integer, preserving the differences. Profile214 uses A=144m and B=1296m so i=j and p-q=2. Unequal clocks are impossible within this representation regardless of search depth. This does not rule out pointwise unequal-clock meetings, nonaffine certificates, or rank-paid paths. The useful lift is changing the obligation from direct coalescence to separately justified smaller-rank payments; graph connectivity work already exists in #18/#20.

## Exact replay and historical intersection

Using #8's affine recurrence at depths 0..16 reproduced 123 cells covering 259 residues mod 65536. Original depths <=14 give 17 cells covering 120 refined residues; new cells contribute 139. Cell counts by depth: 11:1,12:1,13:3,14:12,15:33,16:73. All 123 have equal clocks. Exactly two cells meet k=22 mod 32: k=35062+65536t and k=38518+65536t, equivalently j=1095 or 1203 mod 2048. Both meet at clock 20 with respective affine common endpoints 59049t+31592 and 59049t+34706. The old 17 have no adjacent intersection.

Merged #11 records computational sparse/translated Residual11 witnesses j=17587 and 24391. Only the first is covered: k=562806=38518+65536*8. Thus overlap with the historical Residual11 is nonempty conditional on that replay's membership correctness, but this witness is already known and gives no novel marginal exclusion against a residual that removes #11. Neither the 20 historical rank-paid witnesses listed in #5 (note blob 9401bea774d9ca259cfd32d7e1e3f52bd0710f95) nor the 222 survivors listed in #21 (TSV blob e18680bc72c1841d28b3a141f2cc3f9954fbe393) lie in these two adjacent cells. The latter check uses the j column. These are finite witness lists, not the entire residual. No independent re-execution of the source-pinned sparse/Residual11 classifier or Lean membership proof was performed in this cycle.

Reproduce the affine census with Python 3 (stdlib):
```python
def path(a,b):
    out=[(a,b)]
    while a%2==0:
        a,b=(a//2,b//2) if b%2==0 else (3*a//2,(3*b+1)//2)
        out.append((a,b))
    return out
cells=[]
for d in range(17):
    for r in range(2**d):
        if any(r%2**e==s for e,s,*_ in cells): continue
        right={x:j for j,x in enumerate(path(1296*2**d,89+1296*r))}
        for i,x in enumerate(path(144*2**d,10+144*r)):
            if x in right:
                cells.append((d,r,i,right[x],x))
                break
assert len(cells)==123
assert sum(2**(16-d) for d,*_ in cells)==259
assert sum(d<=14 for d,*_ in cells)==17
assert sum(2**(16-d) for d,*_ in cells if d<=14)==120
assert all(i==j for d,r,i,j,x in cells)
assert [c for c in cells if c[1]%32==22]==[
    (16,35062,20,20,(59049,31592)),
    (16,38518,20,20,(59049,34706))]
def covered(k):
    return any(k%2**d==r for d,r,*_ in cells)
assert covered(22+32*17587)
assert not covered(22+32*24391)
ks=[89622,108598,117270,212758,274486,317974,375062,437974,681142,696022,753174,770230,780822,831190,835094,836118,863766,891414,929974,957942]
assert not any(map(covered,ks))
# For a local copy of the pinned #21 TSV:
# import csv
# with open("backward-m1-survivors.tsv") as f:
#     assert not any(covered(22+32*int(row["j"])) for row in csv.DictReader(f,delimiter="\t"))
```
The exact affine loop and witness intersections were run locally; Lean/lake not installed. No axiom audit in this cycle. The new declarations reportedly audited by the user were not available for independent replay.

## Transfer: Erdős 517 finite-jet extension obstruction

For a normalized complex polynomial jet J=1+sum_{n=1}^N a_n z^n, work modulo z^(N+1). The element x=J-1 is nilpotent. Define L=sum_{m=1}^N (-1)^(m+1)x^m/m in this quotient, then take its polynomial representative of degree <=N. The formal identity exp(log(1+x))=1+x follows by differentiation in the formal power series ring and matching constant term, and truncation respects substitution of nilpotent x. Thus exp(L) is zero-free entire and agrees with J through N. Any prescribed finite support pattern with nonzero constant term is extendible to a zero-free entire function. For a fixed polynomial factor P with P(0) nonzero, first take the normalized quotient jet J/P (with a nonzero scalar absorbed into P) and use the same construction. An initial zero is treated by factoring its power of z. This proves a representation-level obstruction: no contradiction based only on arbitrary finite coefficient constraints of this form can exclude all zero-free entire extensions. It does not produce a globally sparse zero-free entire function. Need a uniform multiscale coercivity or compactness obstruction which uses the global support requirement, not merely one finite truncation. The transfer is a paper lemma, not Lean-certified and not a solution or unconditional reduction of #517.

Next: a generic kernel-checked finite certificate domain/refinement and residual-shrink API, then use actual current residuals as scoring sets and rank-paid path representations. Do not infer unknown proof distribution from the zeta polynomial. 
