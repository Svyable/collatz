"""Replay uniform affine meeting discovery, independent of Lean.
No sampling of integer orbits: exact arithmetic on entire rays.
"""
import argparse
import json

FAMILIES = {
    "adjacent": (4525, 6561, 4526, 6561, 8),
    "profile": (10, 144, 89, 1296, 12),
}

def walk(a, b):
    path = [(a, b)]
    while b % 2 == 0:
        if a % 2:
            a, b = (3*a+1)//2, 3*b//2
        else:
            a, b = a//2, b//2
        path.append((a, b))
    return path

def sweep(a, b, c, d, depth):
    leaves = []
    for h in range(depth + 1):
        modulus = 1 << h
        for r in range(modulus):
            if any(r % row["modulus"] == row["residue"] for row in leaves):
                continue
            left = walk(a+b*r, b*modulus)
            right = walk(c+d*r, d*modulus)
            right_index = {pair: i for i, pair in enumerate(right)}
            for i, pair in enumerate(left):
                if pair in right_index:
                    leaves.append(dict(residue=r, modulus=modulus,
                                       left_steps=i, right_steps=right_index[pair],
                                       meeting=pair))
                    break
    count = sum((1 << depth)//row["modulus"] for row in leaves)
    return dict(depth=depth, covered=count, total=1 << depth, leaves=leaves)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--family", choices=[*FAMILIES, "both"], default="both")
    parser.add_argument("--depth", type=int)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.depth is not None and not 0 <= args.depth <= 16:
        parser.error("depth must be between 0 and 16")
    selected = FAMILIES if args.family == "both" else [args.family]
    result = {}
    for name in selected:
        a, b, c, d, default = FAMILIES[name]
        result[name] = sweep(a, b, c, d, default if args.depth is None else args.depth)
    if args.self_test:
        adj = sweep(*FAMILIES["adjacent"])
        prof = sweep(*FAMILIES["profile"])
        assert (len(adj["leaves"]), adj["covered"]) == (13, 82)
        assert (len(prof["leaves"]), prof["covered"]) == (2, 3)
        assert adj["leaves"][0]["meeting"] == (18920, 19683)
        assert prof["leaves"][0]["meeting"] == (11909, 19683)
    print(json.dumps(result, indent=2))

if __name__ == "__main__":
    main()
