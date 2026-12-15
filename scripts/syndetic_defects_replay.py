#!/usr/bin/env python3
"""Exhaustive finite sanity check, not a proof of the universal theorem."""
def step(n):
    return n // 2 if n % 2 == 0 else (3*n+1)//2

expected = [3,6,7,8,12,12,13,18,19,18,24]
count = 0
max_gaps = []
for m in range(2, 13):
    max_gap = 0
    for mask in range(1, (1 << m)-1):
        def label(n):
            return (mask >> (n % m)) & 1
        ds = [n for n in range(2*m) if label(n) != label(step(n))]
        assert ds, (m,mask)
        assert all((label(n) != label(step(n))) ==
                   (label(n+2*m) != label(step(n+2*m))) for n in range(2*m))
        gap = max(b-a for a,b in zip(ds, ds[1:]+[ds[0]+2*m]))
        assert gap <= 2*m
        max_gap = max(max_gap,gap)
        count += 1
    max_gaps.append(max_gap)
assert count == 8166
assert max_gaps == expected
# Exact sharpness witness, finite arithmetic check of all residues.
assert [n for n in range(6) if (n%3 == 0) != (step(n)%3 == 0)] == [3]
# Perturbation and zero tests.
assert step(1) == 2 and step(0) == 0
assert all(step(n) > 0 for n in range(1,100))
print(f"{count} nonconstant masks; maximum cyclic gaps {max_gaps}; sharp m=3")
