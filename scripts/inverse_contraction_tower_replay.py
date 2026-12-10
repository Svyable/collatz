"""Finite exact regression; not a universal certificate."""
def step(n):
    return n // 2 if n % 2 == 0 else (3*n+1)//2

def iterate(clock, n):
    for _ in range(clock):
        n = step(n)
    return n

def main():
    count = 0
    for s in range(1, 13):
        for k in range(1, 201):
            z = 3*9**s*k-1
            w = 3*8**s*k-1
            assert 0 < w < z and w % 3 == z % 3 == 2
            assert iterate(2*s, w) == 2**s*(z+1)-1
            assert iterate(3*s, 6*w+1) == 6*z+1
            count += 1
    print(f"{count} parameter pairs; {2*count} orbit identities passed")

if __name__ == "__main__":
    main()
