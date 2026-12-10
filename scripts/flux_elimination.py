#!/usr/bin/env python3
"""Finite F2 boundary-flux elimination (NOT a universal proof).

For a 0/1 orbit-invariant label, equality of its endpoints is equivalent
to the corresponding boundary difference being zero modulo 2. The
conservation rows are exact; the finite truncation is only a search.
Every reported unit pivot is replayed as an XOR of original rows.
"""
import argparse

def rows(N):
    for n in range((N-1)//2 + 1):
        yield ("D", n), (2*n, 2*n+1, n)
    for n in range((N-4)//3 + 1):
        yield ("T", n), (3*n+2, 3*n+3, 3*n+4, 2*n+1, 2*n+2)

def bits(indices):
    mask = 0
    for i in indices:
        mask ^= 1 << i
    return mask

def sweep(N):
    base = list(rows(N))
    vectors = [bits(idx) for _, idx in base]
    pivots = {}
    def reduce(v, provenance):
        while v:
            p = v.bit_length()-1
            if p not in pivots:
                break
            w, witness = pivots[p]
            v ^= w
            provenance ^= witness
        return v, provenance
    for i, v in enumerate(vectors):
        w, witness = reduce(v, 1 << i)
        if w:
            pivots[w.bit_length()-1] = w, witness
    found = []
    for k in range(max(0, (N-39)//576 + 1)):
        target = 1 << (39+576*k)
        v, witness = reduce(target, 0)
        if v:
            continue
        replay = 0
        ids = []
        while witness:
            b = witness & -witness
            i = b.bit_length()-1
            replay ^= vectors[i]
            ids.append(base[i][0])
            witness ^= b
        assert replay == target
        found.append((k, ids))
    return len(pivots), found

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--max-index", type=int, default=4096)
    p.add_argument("--self-test", action="store_true")
    p.add_argument("--show-certificate", type=int)
    a = p.parse_args()
    if not 4 <= a.max_index <= 65536:
        p.error("max-index must be 4..65536")
    rank, found = sweep(a.max_index)
    if a.self_test:
        r, f = sweep(4096)
        assert r == 3413 and [k for k, _ in f] == [0]
    print(f"max_index={a.max_index}, rank={rank}, forced_profile_parameters={[k for k,_ in found]}")
    if a.show_certificate is not None:
        for k, cert in found:
            if k == a.show_certificate:
                print("XOR of rows:", cert)
                break
        else:
            print("No certificate within this truncation.")

if __name__ == "__main__":
    main()
