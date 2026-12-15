#!/usr/bin/env python3
"""Landing-identification checks (computational, exact replay).

Labels: everything here is COMPUTATIONAL. Lean-checked counterparts
are in Landing.lean / Recursion.lean / Assembly.lean. This script
checks what Lean in this repo cannot state: textual identity of the
mirror definitions with the repo files they were vendored from, and
`test4 (B / 144) = false` on the 49 discharged parents (the
upstream-shaped Residual11 clause; the mirror clause is Lean-checked
per certificate in the T1 packet).

Upstream Principia definitions are NOT imported or checked here;
that identification remains the pinned-build audit residual.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
T1 = ROOT / "research" / "t1-stepon-assembly"


def norm(s):
    return re.sub(r"\s+", " ", s).strip()


def check_step():
    engine = (ROOT / "Collatz" / "Engine.lean").read_text()
    glue = (T1 / "PaidGlue.lean").read_text()
    pat = r"def collatzStep \(n : ℕ\) : ℕ :=\s*if n % 2 = 0 then n / 2 else \(3 \* n \+ 1\) / 2"
    assert re.search(pat, engine), "Engine collatzStep shape changed"
    assert re.search(pat, glue), "PaidGlue collatzStep shape changed"
    print("step: PaidGlue collatzStep == Collatz/Engine.lean collatzStep (textual)")


def section(glue, start, end):
    i = glue.index("\n" + start) + 1
    j = glue.index(end, i)
    return glue[i:j]


def check_vendored():
    glue = (T1 / "PaidGlue.lean").read_text()
    for repo_file, start, end in [
        ("Collatz/PrincipiaAdjacent.lean",
         "namespace Collatz.PrincipiaAdjacent",
         "end Collatz.PrincipiaAdjacent"),
        ("Collatz/PrincipiaGateFree.lean",
         "namespace Collatz.PrincipiaGateFree",
         "end Collatz.PrincipiaGateFree"),
    ]:
        repo = (ROOT / repo_file).read_text()
        vend = section(glue, start, end)
        # Documented mechanical changes: split_ifs -> split in the
        # vendored copy; imports / #print axioms outside the section.
        repo_body = section(repo, start, end).replace("split_ifs", "split")
        a, b = norm(repo_body), norm(vend)
        if a != b:
            # Report first divergence instead of a bare failure.
            for i, (x, y) in enumerate(zip(a, b)):
                if x != y:
                    print(f"vendored {repo_file}: DIVERGES at {i}: "
                          f"repo={a[max(0,i-60):i+60]!r} vend={b[max(0,i-60):i+60]!r}",
                          file=sys.stderr)
                    break
            else:
                print(f"vendored {repo_file}: length differs "
                      f"{len(a)} vs {len(b)}", file=sys.stderr)
            raise SystemExit(1)
        print(f"vendored: {repo_file} == PaidGlue section "
              f"(modulo split_ifs->split, imports, #print axioms)")


def T(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def orbit(x, length):
    out = []
    for _ in range(length):
        out.append(x)
        x = T(x)
    return out


def forward_check(B, x):
    length = (B.bit_length() - 1 if B > 0 else 0) + 2  # Nat.log2 B + 2
    return any(0 < v and 196609 * v <= B for v in orbit(x, length))


def bank(B, Z):
    H = (B + 1).bit_length()  # Nat.log2 (B+1) + 1
    for d in range(H):
        for h in range(H):
            u = (2**d * Z + 1) // 3**h
            y = 2**h * u - 1
            if (0 < u and 0 < y and y + 1 == 2**h * u
                    and 3**h * u == 2**d * Z + 1 and 196609 * y <= B):
                return True
    return False


def paid_reaches(B, v):
    return any(v in orbit(y, 32)
               for y in range(1, B // 196609 + 1))


def test4(B):
    """Exact mirror of PaidMach.test4."""
    if B < 196609:
        return False  # Lean: LandingChecks.test4_false_of_lt
    fc_b, fc_hi = forward_check(B, B), forward_check(B, 9 * B - 1)
    bk_b, bk_hi = bank(B, B), bank(B, 6 * B - 1)
    s_b, s_hi = paid_reaches(B, B), paid_reaches(B, 9 * B - 1)
    improved = (fc_b or bk_b) and (fc_hi or bk_hi)
    return bool(improved or (fc_b and s_hi) or (s_b and s_hi))


def discharged():
    glue = (T1 / "PaidGlue.lean").read_text()
    paid = [int(x) for x in re.search(
        r"def Paid47 : List ℕ :=\s*\[(.*?)\]", glue, re.S
    ).group(1).replace("\n", " ").split(",") if x.strip()]
    gate = [81044074, 112396906]
    assert len(paid) == 47 and len(set(paid + gate)) == 49
    return paid + gate


def check_rays_and_49():
    mach = (T1 / "PaidMach.lean").read_text()
    rays = [tuple(map(int, m)) for m in re.findall(
        r"\(\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+)\)",
        mach.split("def rays :")[0])]
    assert len(rays) == 18822, len(rays)
    assert all(b % 144 == 10 and d % 144 == 0 and b > 0
               for _, _, b, d in rays)
    print("rays: 18822, all b%144=10, d%144=0, b>0 "
          "(Lean: LandingChecks.rays_landing)")
    for B in discharged():
        assert B % 144 == 10, B
        assert (B - 10) // 144 % 19683 != 12374, B
        assert test4(B // 144) is False, B
    print("49 discharged: B%144=10, not Class11, "
          "test4(B/144)=false for all 49 (computational); "
          "mirror test4(B)=false is Lean-checked per certificate, "
          "so the two Residual11 shapes agree on the discharged set")


if __name__ == "__main__":
    check_step()
    check_vendored()
    check_rays_and_49()
    print("LANDING CHECKS OK (computational; upstream identification "
          "remains open)")
