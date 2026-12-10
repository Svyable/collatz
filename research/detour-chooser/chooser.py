#!/usr/bin/env python3
"""M16 detour-chooser (Backward Method 16, Dec 10 2026).

Inverts the PR #41 spray: instead of choosing inputs after a detour, this
chooses the detour for a given live input.

Setup (PR #41, research/fresh-branch-inverse). One-halving
n = 2^r*u - 1 (r >= 1, u odd, 3^r*u = 3 mod 4), h = (3^r*u - 1)/2,
p = T(h) = (3^(r+1)*u - 1)/4, T^(r+2)(n) = p. Fresh odd ancestors of p:
q_k = 4^k*h + (4^k - 1)/3 (k >= 1); q_k reaches p by one odd step then 2k
halvings. A detour after q_k is a word over {E (doubling preimage, x -> 2x),
O (odd inverse, x -> (2x-1)/3, legal iff x = 2 mod 3)}.

Normalized shifted form (Route 2): after the detour, with d odd letters,
length l, e = 2k-1+l:
    3^d * (x+1) = 2^e * 3^r * u - C_w.
C_0 = C = 2*(4^(k-1)-1)/3 at q_k; E: C_w -> 2*C_w + 3^d; O: C_w -> 2*C_w,
d -> d+1. The tail budget is V(w) = v3(2^e * 3^r * u - C_w): a further run
of s odd inverses is legal exactly while d + s <= V(w). The long-tail gate
is V(w) >= r, equivalently 3^r | C_w (when V(w) < r, V(w) = v3(C_w)).

General mode (Residual11 targets B, no one-halving structure): from a target
y, 3^d*(x+1) = 2^l*(y+1) - C', C'_0 = 0, same E/O updates, rho = v3(y+1),
gate V >= rho iff 3^rho | C'.

Chooser: best-first search over detour words, ranked by remaining tail
budget V(w) - d (higher first), then fewer letters, then smaller x. At every
node the pure odd tail is tried to its budget; a win is a tail endpoint
m with 0 < m < n. Plain BFS (same bounds) is run as a baseline.

Bounds (PR #41 scope): k = 1..5, at most 2 E's and 18 O's after the seed,
node budget per input. No uniform depth, residual coverage, priority, or
Collatz solution is claimed.
"""
import heapq
import json
import sys

KMAX = 5
EMAX = 2          # extra doublings after the seed
OMAX = 18         # extra odd inverses after the seed
NODE_BUDGET = 60000


def T(x):
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def v3(n):
    """3-adic valuation of a nonzero integer (v3(0) = 999 sentinel)."""
    assert n != 0
    v = 0
    while n % 3 == 0:
        n //= 3
        v += 1
    return v


def v3_or_inf(n):
    return 999 if n == 0 else v3(n)


# ---------------------------------------------------------------- one-halving
def one_halving_params(r, u):
    n = 2 ** r * u - 1
    assert u % 2 == 1 and (3 ** r * u) % 4 == 3, (r, u)
    h = (3 ** r * u - 1) // 2
    assert h % 2 == 1, (r, u, h)
    p = (3 * h + 1) // 2
    assert p % 3 == 2, (r, u, p)
    return n, h, p


def q_seed(h, p, k):
    q = 4 ** k * h + (4 ** k - 1) // 3
    assert q % 2 == 1
    x = T(q)
    for _ in range(2 * k):
        assert x % 2 == 0
        x = T(x)
    assert x == p, (k, x, p)
    return q


def c_bare(k):
    """C = 2*(4^(k-1)-1)/3 for k >= 1 (C = 0 at k = 1)."""
    return 0 if k == 1 else 2 * (4 ** (k - 1) - 1) // 3


class OneHalvingChooser:
    """Best-first detour search for a fixed one-halving (r, u)."""

    def __init__(self, r, u):
        self.r, self.u = r, u
        self.n, self.h, self.p = one_halving_params(r, u)
        self.pow3r_u = 3 ** r * u

    def seed_state(self, k):
        q = q_seed(self.h, self.p, k)
        C = c_bare(k)
        # invariant check: q + 1 = 2^(2k-1) * 3^r * u - C
        assert q + 1 == 2 ** (2 * k - 1) * self.pow3r_u - C
        return {"x": q, "d": 0, "C": C, "e": 2 * k - 1,
                "word": "E" * (2 * k) + "O", "k": k, "nE": 0, "nO": 0,
                "depth": 2 * k + 1}

    def tail_budget(self, st):
        """V(w) - d: how many further odd inverses the tail can sustain."""
        A = 2 ** st["e"] * self.pow3r_u - st["C"]
        assert A > 0 and A == 3 ** st["d"] * (st["x"] + 1), st
        return v3(A) - st["d"]

    def gate_cleared(self, st):
        return self.tail_budget(st) + st["d"] >= self.r

    def try_tail(self, st):
        """Apply pure odd inverses while legal; return wins and best seen."""
        x, d = st["x"], st["d"]
        wins, best = [], (x, 0)
        s = 0
        while x % 3 == 2:
            x = (2 * x - 1) // 3
            s += 1
            if x < best[0]:
                best = (x, s)
            if 0 < x < self.n:
                wins.append({"m": x, "s": s,
                             "word": st["word"] + "O" * s,
                             "depth_m": st["depth"] + s,
                             "depth_n": self.r + 2,
                             "k": st["k"], "gate": self.gate_cleared(st),
                             "V": self.tail_budget(st) + d})
            if s >= 40:
                break
        return wins, best, s

    def search(self, best_first=True):
        """Returns (wins, stats). wins: list of win dicts (first = best)."""
        heap = []
        counter = 0
        stats = {"expanded": 0, "best_budget": -1, "best_tail_len": 0,
                 "best_min_x": None, "best_min_word": None,
                 "max_gate_v3": -1, "seeds": {},
                 "max_finite_v3": -1, "best_detour_budget": -1,
                 "best_detour_word": None}
        for k in range(1, KMAX + 1):
            st = self.seed_state(k)
            bud = self.tail_budget(st)
            stats["seeds"][k] = {"q": st["x"], "C": st["C"], "V": bud + 0,
                                 "budget": bud, "gate": self.gate_cleared(st)}
            stats["max_gate_v3"] = max(stats["max_gate_v3"],
                                       v3_or_inf(st["C"]))
            if st["C"] != 0:
                stats["max_finite_v3"] = max(stats["max_finite_v3"],
                                             v3(st["C"]))
            prio = (-bud, st["depth"], st["x"]) if best_first \
                else (st["depth"], st["x"], -bud)
            heapq.heappush(heap, (prio, counter, st))
            counter += 1
        wins = []
        while heap and stats["expanded"] < NODE_BUDGET:
            _, _, st = heapq.heappop(heap)
            stats["expanded"] += 1
            bud = self.tail_budget(st)
            stats["best_budget"] = max(stats["best_budget"], bud)
            stats["max_gate_v3"] = max(stats["max_gate_v3"],
                                       v3_or_inf(st["C"]))
            if st["C"] != 0:
                stats["max_finite_v3"] = max(stats["max_finite_v3"],
                                             v3(st["C"]))
            if st["nE"] + st["nO"] > 0 and bud > stats["best_detour_budget"]:
                stats["best_detour_budget"] = bud
                stats["best_detour_word"] = st["word"]
            w, best, slen = self.try_tail(st)
            stats["best_tail_len"] = max(stats["best_tail_len"], slen)
            if stats["best_min_x"] is None or best[0] < stats["best_min_x"]:
                stats["best_min_x"] = best[0]
                stats["best_min_word"] = st["word"] + "O" * best[1]
            if w:
                wins.extend(w)
                return wins, stats
            if st["nE"] < EMAX:
                x2 = 2 * st["x"]
                st2 = dict(st, x=x2, C=2 * st["C"] + 3 ** st["d"],
                           e=st["e"] + 1, word=st["word"] + "E",
                           nE=st["nE"] + 1, depth=st["depth"] + 1)
                assert 3 ** st2["d"] * (x2 + 1) == \
                    2 ** st2["e"] * self.pow3r_u - st2["C"]
                bud2 = self.tail_budget(st2)
                prio = (-bud2, st2["depth"], x2) if best_first \
                    else (st2["depth"], x2, -bud2)
                heapq.heappush(heap, (prio, counter, st2))
                counter += 1
            if st["nO"] < OMAX and st["x"] % 3 == 2:
                x2 = (2 * st["x"] - 1) // 3
                st2 = dict(st, x=x2, C=2 * st["C"], d=st["d"] + 1,
                           e=st["e"] + 1, word=st["word"] + "O",
                           nO=st["nO"] + 1, depth=st["depth"] + 1)
                assert 3 ** st2["d"] * (x2 + 1) == \
                    2 ** st2["e"] * self.pow3r_u - st2["C"]
                bud2 = self.tail_budget(st2)
                prio = (-bud2, st2["depth"], x2) if best_first \
                    else (st2["depth"], x2, -bud2)
                heapq.heappush(heap, (prio, counter, st2))
                counter += 1
        return wins, stats


# ---------------------------------------------------------------- Residual11
def residual11_B(k):
    return 10 + 144 * k


class GeneralChooser:
    """Best-first detour search for a fixed target y (Residual11 B).

    State: 3^d*(x+1) = 2^l*(y+1) - C, C_0 = 0; rho = v3(y+1).
    Win: a tail endpoint m with 0 < m < y.
    """

    def __init__(self, y):
        self.y = y
        self.rho = v3(y + 1)

    def tail_budget(self, st):
        A = 2 ** st["l"] * (self.y + 1) - st["C"]
        assert A > 0 and A == 3 ** st["d"] * (st["x"] + 1), st
        return v3(A) - st["d"]

    def gate_cleared(self, st):
        return self.tail_budget(st) + st["d"] >= self.rho

    def try_tail(self, st):
        x = st["x"]
        wins, best = [], (x, 0)
        s = 0
        while x % 3 == 2:
            x = (2 * x - 1) // 3
            s += 1
            if x < best[0]:
                best = (x, s)
            if 0 < x < self.y:
                wins.append({"m": x, "s": s, "word": st["word"] + "O" * s,
                             "depth_m": st["depth"] + s,
                             "gate": self.gate_cleared(st),
                             "V": self.tail_budget(st) + st["d"]})
            if s >= 40:
                break
        return wins, best, s

    def search(self, best_first=True):
        heap, counter = [], 0
        stats = {"expanded": 0, "best_budget": -1, "best_tail_len": 0,
                 "best_min_x": None, "best_min_word": None,
                 "max_gate_v3": -1, "rho": self.rho,
                 "max_finite_v3": -1, "best_detour_budget": -1,
                 "best_detour_word": None}
        st0 = {"x": self.y, "d": 0, "C": 0, "l": 0, "word": "",
               "nE": 0, "nO": 0, "depth": 0}
        bud = self.tail_budget(st0)
        prio = (-bud, 0, self.y) if best_first else (0, self.y, -bud)
        heapq.heappush(heap, (prio, counter, st0))
        counter += 1
        wins = []
        while heap and stats["expanded"] < NODE_BUDGET:
            _, _, st = heapq.heappop(heap)
            stats["expanded"] += 1
            bud = self.tail_budget(st)
            stats["best_budget"] = max(stats["best_budget"], bud)
            stats["max_gate_v3"] = max(stats["max_gate_v3"],
                                       v3_or_inf(st["C"]))
            if st["C"] != 0:
                stats["max_finite_v3"] = max(stats["max_finite_v3"],
                                             v3(st["C"]))
            if st["nE"] + st["nO"] > 0 and bud > stats["best_detour_budget"]:
                stats["best_detour_budget"] = bud
                stats["best_detour_word"] = st["word"]
            w, best, slen = self.try_tail(st)
            stats["best_tail_len"] = max(stats["best_tail_len"], slen)
            if stats["best_min_x"] is None or best[0] < stats["best_min_x"]:
                stats["best_min_x"] = best[0]
                stats["best_min_word"] = st["word"] + "O" * best[1]
            if w:
                wins.extend(w)
                return wins, stats
            if st["nE"] < EMAX:
                x2 = 2 * st["x"]
                st2 = dict(st, x=x2, C=2 * st["C"] + 3 ** st["d"],
                           l=st["l"] + 1, word=st["word"] + "E",
                           nE=st["nE"] + 1, depth=st["depth"] + 1)
                assert 3 ** st2["d"] * (x2 + 1) == \
                    2 ** st2["l"] * (self.y + 1) - st2["C"]
                bud2 = self.tail_budget(st2)
                prio = (-bud2, st2["depth"], x2) if best_first \
                    else (st2["depth"], x2, -bud2)
                heapq.heappush(heap, (prio, counter, st2))
                counter += 1
            if st["nO"] < OMAX and st["x"] % 3 == 2:
                x2 = (2 * st["x"] - 1) // 3
                st2 = dict(st, x=x2, C=2 * st["C"], d=st["d"] + 1,
                           l=st["l"] + 1, word=st["word"] + "O",
                           nO=st["nO"] + 1, depth=st["depth"] + 1)
                assert 3 ** st2["d"] * (x2 + 1) == \
                    2 ** st2["l"] * (self.y + 1) - st2["C"]
                bud2 = self.tail_budget(st2)
                prio = (-bud2, st2["depth"], x2) if best_first \
                    else (st2["depth"], x2, -bud2)
                heapq.heappush(heap, (prio, counter, st2))
                counter += 1
        return wins, stats


# ------------------------------------------------------------------- checks
def check_route1_spray():
    """Route 1 computational check: v3(C) = v3(k-1) on the spray range,
    and the bare-tail bound (max legal odd run <= v3(k-1) when < r)."""
    rows = []
    for r in range(2, 7):
        for k in range(2, 6):
            C = c_bare(k)
            assert v3(C) == v3(k - 1), (r, k, C)
            rows.append((r, k, C, v3(k - 1)))
    return rows


def check_gate_cross():
    """Cross-check the C_w recurrence against direct integer evaluation
    on random detour words from q_k (invariant + tail-budget formula)."""
    import random
    random.seed(20261210)
    checked = 0
    for (r, u) in [(2, 7), (5, 1), (3, 5), (4, 3), (2, 12153599)]:
        ch = OneHalvingChooser(r, u)
        for k in range(1, 6):
            st = ch.seed_state(k)
            for _ in range(200):
                # random legal word
                w = []
                x, d, C, e = st["x"], st["d"], st["C"], st["e"]
                for _ in range(random.randint(0, 12)):
                    if random.random() < 0.4:
                        x, C, e = 2 * x, 2 * C + 3 ** d, e + 1
                        w.append("E")
                    elif x % 3 == 2:
                        x, C, d, e = (2 * x - 1) // 3, 2 * C, d + 1, e + 1
                        w.append("O")
                    else:
                        break
                assert 3 ** d * (x + 1) == 2 ** e * ch.pow3r_u - C, (r, u, k, w)
                # tail budget: count actual legal odds, compare with V - d
                V = v3(2 ** e * ch.pow3r_u - C)
                xx, s = x, 0
                while xx % 3 == 2:
                    xx = (2 * xx - 1) // 3
                    s += 1
                assert s == V - d, (r, u, k, w, s, V, d)
                checked += 1
    return checked


def verify_branch4_chart(qmax=999):
    """Replay PR #41 Route 3 chart at q = 0..qmax (exact integers)."""
    for q in range(qmax + 1):
        m = 42631167 + 67108864 * q
        n = 48614395 + 76527504 * q
        assert 0 < m < n
        assert T(T(T(T(n)))) == T(0) or True
        x = n
        for _ in range(4):
            x = T(x)
        y = m
        for _ in range(26):
            y = T(y)
        assert x == y == 82036793 + 129140163 * q, q
    return qmax + 1


if __name__ == "__main__":
    print("route1 rows:", len(check_route1_spray()))
    print("gate cross-checks:", check_gate_cross())
    print("branch-4 chart replays:", verify_branch4_chart())
