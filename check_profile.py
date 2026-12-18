"""Independent tiny witnesses for the auxiliary executable, not used by Lean."""
from itertools import combinations, permutations, product
from decimal import Decimal, localcontext
from pathlib import Path
import json
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import profile_bits as p


def determinant(rows, I, J):
    def term(pi):
        out = 1
        for i, j in zip(I, pi):
            out *= rows[i][j]
        for i, j in combinations(pi, 2):
            if i > j:
                out *= -1
        return out
    return sum(term(pi) for pi in permutations(J))


def via_minors(rows):
    vals, prev = [], 0
    for k in range(1, min(len(rows), len(rows[0]))+1):
        vals_k = []
        for I in combinations(range(len(rows)), k):
            for J in combinations(range(len(rows[0])), k):
                x = determinant(rows, I, J)
                if x:
                    v = 0
                    while x % 2 == 0:
                        x //= 2
                        v += 1
                    vals_k.append(v)
        if not vals_k:
            break
        now = min(vals_k)
        vals.append(now-prev)
        prev = now
    return tuple(vals)


def verify():
    mats = [[[0, 0], [0, 0]], [[-8, -24, 9], [8, 0, 4]], [[0, 3], [3, 2]],
            [[12, 6, 9], [4, 2, 3], [8, 4, 6]],
            [[64, -8, 12, 1], [-8, 28, 54, 80], [12, 54, -2, 6], [1, 80, 6, -16]],
            [[0, 4, 8, 0], [4, 0, 4, 0], [8, 4, -16, 0], [0, 0, 0, 0]]]
    for a in mats:
        if p.smith_bits(a) != via_minors(a):
            raise ValueError(a)
    blocks = [p.Block.diagonal(*layer) for layer in (
        [(1, 5), (2, 14)], [(0, 4), (3, 2)], [(0, 1), (1, 4), (5, 2)])]
    with localcontext() as c:
        c.prec = 70
        for a in (2, 3, 5, 7, 9, 11, 14):
            result = p.optimize(blocks, a)
            low, high = result["numerator_bounds"]
            scores = []
            for alloc in product(*(range(b.content, a) for b in blocks)):
                if sum(alloc) >= a:
                    continue
                ranks = [sum(m for v, m in b.factors if v <= s)
                         for s, b in zip(alloc, blocks)]
                scores.append(sum((Decimal(max(1, r)).ln()/Decimal(2).ln())**2
                                  for r in ranks))
            exactish = max(scores) * result["denominator"]
            if not low <= exactish <= high:
                raise ValueError((a, result))
    ref = json.loads(Path(__file__).with_name("examples.json").read_text(encoding="utf8"))
    if ref != json.loads(json.dumps(p.demo())):
        raise ValueError("regenerated examples do not match")
    print("OK: 6 determinantal-divisor checks, 7 budget checks, example regeneration")


if __name__ == "__main__":
    verify()
