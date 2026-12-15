"""Exact supplementary checks for CompanionBorrow.lean (not an infinite proof)."""
def step(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def require(condition, msg):
    if not condition:
        raise RuntimeError(msg)


a, d = 7788242, 43046721
for t in range(64):
    k = 741 + 4096 * t
    parent = 10 + 144 * k
    x = 9 * parent - 1
    for _ in range(16):
        require(parent < x, ("stem", t, x))
        x = step(x)
    require(x == a - 1 + d * t, ("stem formula", t, x))
    require(step(parent) < parent, ("left arm", t))

for clock in (0, 1, 5, 16, 17, 48, 75, 128, 256, 1024):
    modulus = 2 ** clock
    for lower in (0, 1, 10**30):
        residue = (-a * pow(d, -1, modulus)) % modulus
        t = lower + (residue - lower) % modulus
        parent = 106714 + 589824 * t
        x = 9 * parent - 1
        for _ in range(clock + 1):
            require(parent < x, ("right arm", clock, lower))
            x = step(x)

x = 9 * 106714 - 1
for _ in range(75):
    require(x > 106714, "base-row early crossing")
    x = step(x)
require(x == 75106 < 106714, "base-row later crossing: not a nontermination claim")
print("PASS 64 affine stems, 30 cofinal witnesses, and one eventual-crossing control")
