# P r k := k==r : per-residue clock exists, no uniform clock (finite window)
for K in range(50):
    assert not all(K==r for r in range(50))
assert all(any(k==r for k in range(50)) for r in range(50))
print("nonray check OK")
