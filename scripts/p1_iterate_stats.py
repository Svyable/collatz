# Vendored unchanged logic from Svyable/unsolved-math-lab PR #39, commit 7ed84a48d790e4f97cab3be4d9b4e64513090cd0.
# The seeded 9,123 finite cases are not a uniform theorem.
"""Follow-up: iteration-count distribution, random-u sweep, special branches.
Imports the machinery from explore_exit.py by exec'ing it up to part 5 (it prints;
we just reuse the functions). Simpler: copy the core defs here (self-contained)."""
import random, collections

def T(n):
    return (3*n+1)//2 if n & 1 else n//2
def it(n, j):
    for _ in range(j):
        n = T(n)
    return n
def v2(n):
    assert n > 0
    return (n & -n).bit_length() - 1
def block(x):
    assert x & 1
    s = v2(x + 1)
    u = (x + 1) // 2**s
    g = v2(3**s * u - 1)
    z = (3**s * u - 1) // 2**g
    return s, u, g, z

def F_step(w):
    s, u, g, _ = block(w)
    if g >= 2:
        m2 = (w-1)//2
        if m2 & 1:
            return (m2, 'lemmaA', s+2, s+1)
        t = v2(m2); q = m2//2**t
        if s+1 >= t:
            return (q, 'lemmaA', s+2, s+1-t)
        return (q, 'lemmaA', t+1, 0)
    y, m = w, (w-1)//2
    steps = 0
    while True:
        s, up, gp, _ = block(y)
        assert gp == 1, (w, y, s, gp)
        gm = v2(3**(s-1)*up - 1)
        assert gm >= 2
        B = (3**(s-1)*up - 1)//2**gm
        kp = (gm-2)//2
        mprime = 3**(kp+1)*B
        zk = 1 + 3**(kp+1)*2**(gm-1-2*kp)*B
        if gm % 2 == 1:
            return (mprime, 'M2', steps + s+1+2*kp+3, 1)
        sp, upp, gpp, _ = block(zk)
        assert sp >= 2
        if gpp >= 2:
            return (mprime, 'lemmaA-next', steps + s+1+2*kp + sp+2, sp+1)
        steps += s+1+2*kp
        y, m = zk, mprime

def step0(n, r, h, u):
    """Returns ('descent', pt) or ('meeting', A, B, mprime), T^A(n)=T^B(mprime)."""
    k = (h-2)//2
    w = (3**(r-1)*u - 1)//2**h
    m = 3**(k+1)*w
    y = 2*m+1
    base = r+1+2*k
    steps = 0
    while True:
        if y < n:
            return ('descent', y, None, None, None)
        s, up, gp, _ = block(y)
        assert gp == 1
        gm = v2(3**(s-1)*up - 1)
        B = (3**(s-1)*up - 1)//2**gm
        kp = (gm-2)//2
        mprime = 3**(kp+1)*B
        zk = 1 + 3**(kp+1)*2**(gm-1-2*kp)*B
        if zk < n:
            return ('descent', zk, None, None, None)
        if gm % 2 == 1:
            return ('meeting', None, base + steps + s+1+2*kp+3, 1, mprime)
        sp, upp, gpp, _ = block(zk)
        if gpp >= 2:
            return ('meeting', None, base + steps + s+1+2*kp + sp+2, sp+1, mprime)
        steps += s+1+2*kp
        y, m = zk, mprime

def iterate_full(n, r, h, u, cap=2000):
    """Returns (outcome, n_iters, a, b, w_final, max_ratio_w_over_n)."""
    oc, pt, A, B, w = step0(n, r, h, u)
    if oc == 'descent':
        return ('closed_descent', 0, None, None, None, None)
    assert it(n, A) == it(w, B)
    a, b = A, B
    if w < n:
        return ('closed_meeting', 0, a, b, w, w/n)
    seen = {w}
    maxratio = w/n
    for i in range(cap):
        w2, kind, aw, bw = F_step(w)
        if aw >= b:
            a, b = a + aw - b, bw
        else:
            b = b - aw + bw
        w = w2
        assert it(n, a) == it(w, b), (n, a, b, w, i)
        maxratio = max(maxratio, w/n)
        if w < n:
            return ('closed_iterated', i+1, a, b, w, maxratio)
        if w in seen:
            return ('cycle', i+1, a, b, w, maxratio)
        seen.add(w)
        if w > 10**1000:
            return ('blowup', i+1, a, b, w, maxratio)
    return ('runaway', cap, a, b, w, maxratio)

# ---- (1) iteration-count distribution on the structured sweep
itercount = collections.Counter()
maxa = 0; maxratio_all = 0.0; worst = None
res = collections.Counter()
for r in range(2, 65):
    for h in range(2, 129, 2):
        mod = 2**(h+1)
        u0 = ((1 + 2**h) * pow(3**(r-1), -1, mod)) % mod
        for u in (u0, u0+mod, u0+3*mod):
            n = 2**r*u - 1
            k = (h-2)//2
            w = (3**(r-1)*u - 1)//2**h
            m = 3**(k+1)*w
            y = 2*m+1
            s, up, gp, _ = block(y)
            if gp != 1:
                continue
            oc, ni, a, b, wf, mr = iterate_full(n, r, h, u)
            res[oc] += 1
            itercount[ni] += 1
            if a and a > maxa:
                maxa = a
            if mr and mr > maxratio_all:
                maxratio_all = mr; worst = (n, r, h, ni, mr)
print("(1) structured sweep outcomes:", dict(res))
print("    iteration-count distribution (iters -> #instances):", dict(sorted(itercount.items())))
print("    max composed step-count a:", maxa)
print("    max w/n ratio along any iteration:", maxratio_all, "at", worst)

# ---- (2) random-u sweep: random odd u with exact (r,h), h even, exit g'=1
random.seed(20261210)
res2 = collections.Counter()
itercount2 = collections.Counter()
tried = 0
while tried < 3000:
    r = random.randint(2, 40)
    h = random.randrange(2, 60, 2)
    mod = 2**(h+1)
    u0 = ((1 + 2**h) * pow(3**(r-1), -1, mod)) % mod
    # random u in the same residue class, up to ~2^200
    u = u0 + mod * random.randint(0, 2**60)
    if u % 2 == 0:
        u += mod
    n = 2**r*u - 1
    assert v2(3**r*u - 1) == 1 and v2(3**(r-1)*u - 1) == h
    k = (h-2)//2
    w = (3**(r-1)*u - 1)//2**h
    m = 3**(k+1)*w
    y = 2*m+1
    s, up, gp, _ = block(y)
    if gp != 1:
        continue
    tried += 1
    oc, ni, a, b, wf, mr = iterate_full(n, r, h, u)
    res2[oc] += 1
    itercount2[ni] += 1
print("(2) random-u sweep (3000 exit instances):", dict(res2))
print("    iteration-count distribution:", dict(sorted(itercount2.items())))

# ---- (3) special branches singled out in the note §5
print("(3) special branches:")
for (r, hset) in [(2, {2}), (3, {2, 4})]:
    for h in sorted(hset):
        mod = 2**(h+1)
        u0 = ((1 + 2**h) * pow(3**(r-1), -1, mod)) % mod
        for u in (u0, u0+mod, u0+3*mod):
            n = 2**r*u - 1
            k = (h-2)//2
            w = (3**(r-1)*u - 1)//2**h
            m = 3**(k+1)*w
            y = 2*m+1
            s, up, gp, _ = block(y)
            tag = 'EXIT' if gp == 1 else f'bridge g\'={gp}'
            oc = ''
            if gp == 1:
                oc, ni, a, b, wf, mr = iterate_full(n, r, h, u)
                oc = f'{oc} iters={ni} final_w={wf} (a={a},b={b})'
            print(f"  r={r} h={h} u={u} n={n} y_k={y} s={s} g'={gp} {tag} -> {oc}")
