"""Verify a split and signed permutation certificate directly, without clock.py."""
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
import json


def require(cond, label):
    if not cond:
        raise ValueError(label)


def verify(data):
    rows = data["rows"]
    r = len(rows)
    H, A, Z = (data[s] for s in ("hyperbolic", "anisotropic", "zero"))
    h, a = len(H), len(A)
    require(a <= 2 and all(len(pair) == 2 for pair in H), "split dimensions")
    seq = [v for pair in H for v in pair] + A + Z
    n = h+a
    require(len(seq) == r and n == data["log2_min"] and 1 << n == data["min_rank"], "rank")
    require(all(type(x) is int and 0 <= x < 1 << r for x in seq + rows), "mask width")
    require(all(x >> i << i == x for i,x in enumerate(rows)), "triangular")
    piv = [0]*r
    for x in seq:
        while x:
            k = (x & -x).bit_length() - 1
            if not piv[k]:
                piv[k] = x
                break
            x ^= piv[k]
        require(x != 0, "split basis is dependent")

    def evaluate(x):
        return sum((row & x).bit_count() for i,row in enumerate(rows) if x >> i & 1) & 1

    for i, x in enumerate(seq):
        require(evaluate(x) == (2*h <= i < 2*h+a), "wrong square in split")
    for i, j in combinations(range(r),2):
        pair = (i//2 == j//2 and j < 2*h) or (2*h <= i < j < 2*h+a)
        x, y = seq[i], seq[j]
        require((evaluate(x ^ y) ^ evaluate(x) ^ evaluate(y)) == pair, "wrong polar entry")
    moves = data["moves"]
    require(len(moves) == r, "missing move")
    for i,(s,t) in enumerate(moves):
        require(all(type(x) is int and 0 <= x < 1 << n for x in (s,t)), "move width")
        require((s & t).bit_count() % 2 == (rows[i]>>i & 1), "square")
        for j in range(i+1,r):
            u,v = moves[j]
            require(((s & v).bit_count() + (u & t).bit_count()) % 2 ==
                    (rows[i]>>j & 1), "commutation")
    return data["min_rank"]


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("input", type=Path)
    item = json.loads(p.parse_args().input.read_text(encoding="utf-8-sig"))
    print("minimum rank:", verify(item))


if __name__ == "__main__":
    main()
