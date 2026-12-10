#!/usr/bin/env python3
"""Exact affine replay: universal coefficient identities, not a Lean certificate."""
from dataclasses import dataclass

@dataclass(frozen=True)
class Affine:
    a: int
    b: int

    def step(self):
        # An even coefficient fixes parity on the entire ray t >= 0.
        assert self.b % 2 == 0
        if self.a % 2:
            return Affine((3 * self.a + 1) // 2, 3 * self.b // 2)
        return Affine(self.a // 2, self.b // 2)

    def walk(self, n):
        x = self
        for _ in range(n):
            x = x.step()
        return x

def main():
    assert Affine(3178, 4608).walk(5) == Affine(298, 432)
    assert Affine(28601, 41472).walk(9) == Affine(4525, 6561)
    assert Affine(2681, 3888).walk(4) == Affine(4526, 6561)
    for r, modulus, n, target in [
        (35062, 65536, 20, Affine(31592, 59049)),
        (116982, 131072, 21, Affine(158105, 177147)),
    ]:
        left = Affine(10 + 144 * r, 144 * modulus)
        right = Affine(89 + 1296 * r, 1296 * modulus)
        assert left.walk(n) == right.walk(n) == target
        print(f"k={r}+{modulus}t: both arms meet in {n} steps at {target.a}+{target.b}t")
    print("Exact affine parity/coefficients checked; no claim of sparse residual membership.")

if __name__ == "__main__":
    main()
