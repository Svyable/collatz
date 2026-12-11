# Each row contains the physical target and anchor, two independent meetings,
# and the tuple (request index, source origin, source stride, parent origin,
# parent stride, ray parameter) from the pinned external ledger.
ROWS = [[66026602,386794,[27,18,9683],[40,31,2585],[128,101871,82944,386794,314928,0]],[82394218,362026,[35,24,3827],[48,37,3062],[0,615,576,154,144,2513]],[93453418,11386,[43,38,17],[48,35,386],[0,615,576,154,144,78]],[98503786,170938,[33,27,6095],[45,39,362],[0,615,576,154,144,1186]],[36526186,285274,[43,33,20],[45,38,3620],[0,615,576,154,144,1980]]]

def step(n):
    return (3*n + 1)//2 if n % 2 else n//2

def orbit(n, depth):
    out = [n]
    for _ in range(depth):
        out.append(step(out[-1]))
    return out

for b, c, (i, j, x), (u, v, y), (_, s, ds, c0, dc, t) in ROWS:
    assert b % 144 == c % 144 == 10 and 0 < c < b
    assert c0 + dc*t == c
    source = s + ds*t
    assert min(orbit(source, source.bit_length())) == source
    assert orbit(b, i)[i] == orbit(c, j)[j] == x
    assert orbit(9*b - 1, u)[u] == orbit(9*c - 1, v)[v] == y
    assert set(orbit(b, 48)).isdisjoint(orbit(9*b - 1, 48))
    assert 1769481*c >= b
print("Five exact two-arm clock packets; five request source traces; no direct meeting at depth 48")
