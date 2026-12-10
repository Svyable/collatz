# Vendored unchanged logic from Svyable/unsolved-math-lab PR #39, commit 7ed84a48d790e4f97cab3be4d9b4e64513090cd0.
# Bounded arithmetic regression; not a proof of Collatz or of F termination.
"""Cell 1 — even-valuation exit: exploration of the second meeting identity.

Setup (from Svyable/postprint 723090fa, research/collatz-one-halving-bridge-20261209.md):
  T = shortcut Collatz; n = 2^r u - 1, r >= 2, u odd, g = v2(3^r u - 1) = 1.
  h = v2(3^(r-1) u - 1) >= 2, w = (3^(r-1) u - 1)/2^h odd, k = floor((h-2)/2),
  m = 3^(k+1) w.  Chain: T^(r+1+2j)(n) = y_j = 1 + 3^(j+1) 2^(h-1-2j) w, 0<=j<=k.
  h odd -> y_k = 4m+1, meeting T^(r+2k+4)(n) = T(m)   [first meeting identity]
  h even -> y_k = 2m+1, s = v2(y_k+1) >= 2, u' = (y_k+1)/2^s odd,
            g' = v2(3^s u' - 1); if g' >= 2, lemma A bridges to m.
            THE EXIT is g' = 1.

This script pins and tests the SECOND meeting identity, one cascade level down:
  Let g_m = v2(3^(s-1) u' - 1)  (twin halving count at m = (y_k-1)/2),
      B = (3^(s-1) u' - 1)/2^g_m (odd), A = T^s(m) = 2^(g_m-1) B,
      z = T^(s+1)(y_k) = (3^s u' - 1)/2 = 3A + 1, so z - 1 = 3 * 2^(g_m-1) B.
  The (1,1)-chain from z runs k' = floor((g_m-2)/2) blocks to
      z_{k'} = 1 + 3^(k'+1) 2^e B, e in {1,2}.
  Claim M2 (g_m odd):  z_{k'} = 4m'+1, m' = 3^(k'+1) B, and
      T^(s+1+2k'+3)(y_k) = T(m').
  Claim R2 (g_m even): z_{k'} = 2m'+1, m' = 3^(k'+1) B, a NEW exit point
      (climb s' = v2(z_{k'}+1) >= 2); the cascade recurses.
  The bridge is smaller-origin iff m' < n.
"""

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
    """Return (s, u', g, z) for odd x: climb s, odd part u', halvings g,
    next odd point z = (3^s u' - 1)/2^g."""
    assert x & 1
    s = v2(x + 1)
    u = (x + 1) // 2**s
    g = v2(3**s * u - 1)
    z = (3**s * u - 1) // 2**g
    return s, u, g, z

# ---------------------------------------------------------------- sanity: §1/§2 replay (note's script, extended counts)
counts = [0]*8
for r in range(2, 65):
    for h in range(2, 129):
        mod = 2**(h+1)
        u0 = ((1 + 2**h) * pow(3**(r-1), -1, mod)) % mod
        for u in (u0, u0+mod, u0+3*mod):
            n = 2**r*u - 1
            e = 3**r*u - 1
            assert v2(e) == 1 and v2(3**(r-1)*u - 1) == h
            k = (h-2)//2
            w = (3**(r-1)*u - 1)//2**h
            m = 3**(k+1)*w
            y = e//2
            assert it(n, r+1) == y
            for j in range(k):
                assert v2(y+1) == 1 and v2(3*((y+1)//2) - 1) == 1
                y = it(y, 2)
            assert y == 1 + 2**(h-1-2*k)*m
            counts[0] += 1
            if h % 2:
                assert y == 4*m+1 and it(y, 3) == T(m)
                counts[1] += 1
            else:
                assert y == 2*m+1 and v2(y+1) >= 2
                s = v2(y+1); g = v2(3**s*((y+1)//2**s) - 1)
                if g >= 2:
                    assert it(y, s+2) == it(m, s+1)
                    counts[2] += 1
print("sanity §1/§2 counts (expect [24003,11907,5973,...]):", counts[:3])
assert counts[:3] == [24003, 11907, 5973]

# ---------------------------------------------------------------- the EXIT: h even, g' = 1
# collect exit instances and test M2 / R2 / smaller-origin
import collections
stat = collections.Counter()
obstruct = []   # (n, r, h, s, g_m, m, mprime) with g_m odd but m' >= n
meet_small = [] # examples with g_m odd and m' < n
rec_ex = []     # g_m even recursion examples
fwd_descent = 0
for r in range(2, 65):
    for h in range(2, 129, 2):   # h even only
        mod = 2**(h+1)
        u0 = ((1 + 2**h) * pow(3**(r-1), -1, mod)) % mod
        for u in (u0, u0+mod, u0+3*mod):
            n = 2**r*u - 1
            k = (h-2)//2
            w = (3**(r-1)*u - 1)//2**h
            m = 3**(k+1)*w
            y = 1 + 2**(h-1-2*k)*m     # y_k = 2m+1
            assert y == 2*m+1 and it(n, r+1+2*k) == y
            s, up, gp, znext = block(y)
            assert s >= 2
            if gp != 1:
                continue               # multi-halving bridge case, not the exit
            stat['exit'] += 1
            # twin data at m
            gm = v2(3**(s-1)*up - 1)
            assert gm >= 2, (n, r, h, s, up, gm)   # lemma: g'=1 forces g_m>=2
            B = (3**(s-1)*up - 1)//2**gm
            assert B & 1
            A = it(m, s)
            assert A == 2**(gm-1)*B
            z = it(y, s+1)
            assert z == 3*A + 1 == (3**s*up - 1)//2
            assert z - 1 == 3 * 2**(gm-1) * B
            kp = (gm-2)//2
            mprime = 3**(kp+1)*B
            # walk the (1,1)-chain from z
            zz = z
            for j in range(kp):
                assert zz % 8 == 1, (n, zz)
                zz = it(zz, 2)
                assert zz == 1 + 3**(j+2)*2**(gm-1-2*(j+1))*B
            zk = zz
            assert zk == 1 + 3**(kp+1)*2**(gm-1-2*kp)*B
            if zk < n:
                fwd_descent += 1
            if gm % 2 == 1:
                # M2: meeting identity
                assert zk == 4*mprime + 1, (n, zk, mprime)
                assert it(y, s+1+2*kp+3) == T(mprime), (n, r, h, s, gm)
                stat['M2_meeting'] += 1
                if mprime < n:
                    stat['M2_smaller'] += 1
                    if len(meet_small) < 5:
                        meet_small.append((n, r, h, s, gm, m, mprime))
                else:
                    stat['M2_NOT_smaller'] += 1
                    obstruct.append((n, r, h, s, gm, m, mprime))
            else:
                # R2: recursion to a new exit
                assert zk == 2*mprime + 1, (n, zk, mprime)
                sp, upp, gpp, _ = block(zk)
                assert sp >= 2
                stat['R2_recurse'] += 1
                stat[f'R2_next_g_{gpp}'] += 1
                if len(rec_ex) < 5:
                    rec_ex.append((n, r, h, s, gm, m, mprime, zk, sp, gpp))
print("exit stats:", dict(stat))
print("forward-descent zk<n count:", fwd_descent)
print("M2 smaller-origin examples (n,r,h,s,g_m,m,m'):", meet_small)
print("M2 NOT-smaller count:", len(obstruct), "first few:", obstruct[:8])
print("R2 recursion examples (n,r,h,s,g_m,m,m',z_k,s',g''):", rec_ex)

# ---------------------------------------------------------------- part 3: exact smaller-origin condition + full cascade
print()
print("=== exact m' < n condition (M2 cases only) ===")
import math
# approximate predictor: m'/n ~ (3/2)^(r+s-1) * (3/4)^k * (sqrt3/2)^g_m / (4*sqrt3)
# test: predict m'<n iff log-ratio < 0
pred_ok = pred_bad = 0
worst = []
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
            gm = v2(3**(s-1)*up - 1)
            if gm % 2 == 0:
                continue
            B = (3**(s-1)*up - 1)//2**gm
            mprime = 3**((gm-1)//2)*B
            lr = ((r+s-1)*math.log(1.5) + k*math.log(0.75)
                  + gm*math.log(math.sqrt(3)/2) - math.log(4*math.sqrt(3)))
            pred = lr < 0
            actual = mprime < n
            if pred == actual:
                pred_ok += 1
            else:
                pred_bad += 1
                worst.append((n, r, h, s, gm, k, lr, actual))
print(f"approx predictor: ok={pred_ok} bad={pred_bad}")
print("predictor failures (first 6):", worst[:6])

# m'<n rate by s (M2 cases)
bys = collections.defaultdict(lambda: [0, 0])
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
            gm = v2(3**(s-1)*up - 1)
            if gm % 2 == 0:
                continue
            B = (3**(s-1)*up - 1)//2**gm
            mprime = 3**((gm-1)//2)*B
            bys[s][0] += 1
            bys[s][1] += int(mprime < n)
print("M2 m'<n rate by climb s:", {s: f"{v[1]}/{v[0]}" for s, v in sorted(bys.items())})
byg = collections.defaultdict(lambda: [0, 0])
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
            gm = v2(3**(s-1)*up - 1)
            if gm % 2 == 0:
                continue
            B = (3**(s-1)*up - 1)//2**gm
            mprime = 3**((gm-1)//2)*B
            byg[gm][0] += 1
            byg[gm][1] += int(mprime < n)
print("M2 m'<n rate by g_m:", {g: f"{v[1]}/{v[0]}" for g, v in sorted(byg.items())})

# ---------------------------------------------------------------- part 4: full cascade classification
print()
print("=== cascade classification over all exit instances ===")
def cascade(n, r, h, depth_cap=200):
    """Follow the exit cascade from y_k. Returns (outcome, rounds, detail).
    outcome in {'closed_meeting','closed_descent','useless_meeting','runaway','blowup'}.
    A round: exit y (twin m, block (s,1), g_m, B, chain to z_k, m').
      - forward descent if y < n or z_k < n  -> closed_descent
      - g_m odd: M2 meeting with m'; useful iff m' < n
      - g_m even: new exit z_k; if its block g'' >= 2: lemma A meets m';
        if g'' == 1: recurse with y := z_k, m := m'.
    """
    k = (h-2)//2
    w = (3**(r-1)*u_global - 1)//2**h
    m = 3**(k+1)*w
    y = 2*m+1
    rounds = 0
    while rounds < depth_cap:
        rounds += 1
        if y < n:
            return ('closed_descent', rounds, f'y={y}<n at round {rounds}')
        s, up, gp, _ = block(y)
        assert gp == 1 and s >= 2, (n, y, s, gp)
        gm = v2(3**(s-1)*up - 1)
        assert gm >= 2
        B = (3**(s-1)*up - 1)//2**gm
        kp = (gm-2)//2
        mprime = 3**(kp+1)*B
        # chain end z_k = 1 + 3^(kp+1) 2^(gm-1-2kp) B
        zk = 1 + 3**(kp+1)*2**(gm-1-2*kp)*B
        if zk > 10**60:
            return ('blowup', rounds, f'zk huge at round {rounds}')
        if zk < n:
            return ('closed_descent', rounds, f'z_k={zk}<n at round {rounds}')
        if gm % 2 == 1:
            # M2 meeting with m'
            if mprime < n:
                return ('closed_meeting', rounds, f'M2 m\'={mprime}<n={n} round {rounds}')
            return ('useless_meeting', rounds, f'M2 m\'={mprime}>=n={n} round {rounds}')
        # g_m even: new exit zk = 2m'+1; check its block
        assert zk == 2*mprime + 1
        sp, upp, gpp, _ = block(zk)
        assert sp >= 2
        if gpp >= 2:
            # lemma A at zk meets m'
            if mprime < n:
                return ('closed_meeting', rounds, f'lemmaA m\'={mprime}<n={n} round {rounds}')
            return ('useless_meeting', rounds, f'lemmaA m\'={mprime}>=n={n} round {rounds}')
        y, m = zk, mprime
    return ('runaway', depth_cap, f'still exiting after {depth_cap} rounds')

u_global = None
outcomes = collections.Counter()
round_hist = collections.Counter()
examples = collections.defaultdict(list)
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
            u_global = u
            oc, rnd, det = cascade(n, r, h)
            outcomes[oc] += 1
            round_hist[(oc, rnd)] += 1
            if len(examples[oc]) < 4:
                examples[oc].append((n, r, h, det))
print("cascade outcomes (6123 exit instances):", dict(outcomes))
for oc in ['closed_meeting', 'closed_descent', 'useless_meeting', 'runaway', 'blowup']:
    print(f"  {oc}: {examples[oc]}")
print("round histogram:", dict(sorted(round_hist.items())))

# ---------------------------------------------------------------- part 5: ITERATED cascade (second-order bridge)
print()
print("=== iterated cascade: continue through larger origins ===")
def F_step(w):
    """One F-step from odd origin w. Returns (w_next, kind, a_w, b_w) with
    T^{a_w}(w) = T^{b_w}(w_next) exact. kind in {'lemmaA','M2','lemmaA-next'}.
    If w's own orbit has a block with g>=2, lemma A fires immediately.
    If g==1, the exit cascade runs until M2 or lemma-A fires."""
    s, u, g, _ = block(w)
    if g >= 2:
        # lemma A: T^{s+2}(w) = T^{s+1}((w-1)/2); twin may be even if s == 1.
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
        if steps > 10**6 or y > 10**1000:
            raise RuntimeError('cascade blowup')

def step0_meeting(n, r, h):
    """Step 0: exit cascade from y_k on n's orbit.
    Returns ('descent', point) | ('meeting', A, B, mprime) with T^A(n)=T^B(mprime).
    Descent points are genuinely on n's orbit here."""
    k = (h-2)//2
    w = (3**(r-1)*u_global2 - 1)//2**h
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

def iterate(n, r, h, cap=500):
    """Full iterated bridge. Returns (outcome, detail, a, b, w_final)."""
    oc, pt, A, B, w = step0_meeting(n, r, h)
    if oc == 'descent':
        return ('closed_descent', f'descent at {pt}', None, None, None)
    assert it(n, A) == it(w, B), (n, A, B, w)
    a, b = A, B
    if w < n:
        return ('closed_meeting', f'round-0 meeting m\'={w}', a, b, w)
    seen = {w}
    for i in range(cap):
        w2, kind, aw, bw = F_step(w)
        # compose T^a(n) = T^b(w) with T^aw(w) = T^bw(w2)
        if aw >= b:
            a, b = a + aw - b, bw
        else:
            b = b - aw + bw
        w = w2
        assert it(n, a) == it(w, b), (n, a, b, w, i)
        if w < n:
            return ('closed_iterated', f'iter {i+1} ({kind}) w\'={w}', a, b, w)
        if w in seen:
            return ('cycle', f'cycle at {w} after {i+1} iters', a, b, w)
        seen.add(w)
        if w > 10**1000:
            return ('blowup', f'w huge after {i+1} iters', a, b, w)
    return ('runaway', f'no landing after {cap} iters', a, b, w)

u_global2 = None
res = collections.Counter()
ex2 = collections.defaultdict(list)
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
            u_global2 = u
            oc, det, a, b, wf = iterate(n, r, h)
            res[oc] += 1
            if len(ex2[oc]) < 5:
                ex2[oc].append((n, r, h, det, a, b, wf))
print("iterated outcomes (6123 exit instances):", dict(res))
for oc in ['closed_descent', 'closed_meeting', 'closed_iterated', 'cycle', 'runaway', 'blowup']:
    print(f"  {oc}: {ex2[oc]}")
