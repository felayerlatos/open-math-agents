"""Standard-library companions to Dyadic and FourEight. Python >= 3.10.

The optimizer brackets the *asymptotic log parameter* B_a^2. It does
not purport to evaluate the finite length for general forms. Only the
mod-4 length routine for ordinary norms has that meaning.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import combinations, product
from math import isqrt
import json


def v2(x):
    if x == 0:
        raise ValueError("finite valuation requested for zero")
    return (x & -x).bit_length() - 1


def smith_bits(rows):
    """All finite 2-adic Smith valuations of an integer matrix, in order.

    Pivot at minimum valuation, eliminating over the local ring.
    The active Bareiss block is the Schur complement times prev.
    Row and column permutations are independent, even for symmetric input.
    """
    a = [list(row) for row in rows]
    if a and any(len(row) != len(a[0]) or any(type(x) is not int for x in row)
                 for row in a):
        raise ValueError("expected a rectangular integer matrix")
    prev, out = 1, []
    while a and a[0]:
        piv = min(((v2(x), i, j) for i, row in enumerate(a)
                  for j, x in enumerate(row) if x), default=None)
        if piv is None:
            break
        cost, i, j = piv
        out.append(cost - v2(prev))
        a[0], a[i] = a[i], a[0]
        for row in a:
            row[0], row[j] = row[j], row[0]
        p = a[0][0]
        new = []
        for row in a[1:]:
            nxt = []
            for x, y in zip(row[1:], a[0][1:]):
                q, rem = divmod(p*x - row[0]*y, prev)
                if rem:
                    raise ArithmeticError("nonexact Bareiss step")
                nxt.append(q)
            new.append(nxt)
        prev, a = p, new
    if out != sorted(out) or (out and out[0] < 0):
        raise ArithmeticError("invalid valuation order")
    return tuple(out)


@dataclass(frozen=True)
class Block:
    content: int | None  # None means the zero polynomial
    factors: tuple        # pairs (polar valuation, multiplicity)

    @classmethod
    def form(cls, upper):
        """Q=sum_{i<=j} upper[i][j] x_i x_j. Lower triangle must vanish."""
        n = len(upper)
        if n == 0 or any(len(row) != n or any(row[:i]) or
                         any(type(x) is not int for x in row)
                         for i, row in enumerate(upper)):
            raise ValueError("expected a nonempty upper triangular integer array")
        c = min((v2(x) for row in upper for x in row if x), default=None)
        p = [[upper[i][j]+upper[j][i] for j in range(n)] for i in range(n)]
        return cls(c, tuple(sorted(Counter(smith_bits(p)).items())))

    @classmethod
    def diagonal(cls, *layers):
        """Each pair (c,m) contributes 2^c times a norm on m coordinates."""
        if not layers or any(type(c) is not int or c < 0 or type(m) is not int or m < 1
                             for c, m in layers):
            raise ValueError("need nonnegative costs and positive multiplicities")
        counts = Counter()
        for c, m in layers:
            counts[c+1] += m
        return cls(min(counts)-1, tuple(sorted(counts.items())))

    def options(self, a):
        r = 0
        if self.factors[0][0] > self.content:
            yield self.content, 0
        for s, count in self.factors:
            if s >= a:
                break
            r += count
            yield s, r


BITS = 44
UNIT = 1 << BITS


def log_interval(n):
    """Enclose UNIT*log2(max(1,n)) with integer endpoints, no floats."""
    if n <= 1:
        return 0, 0
    e = n.bit_length()-1
    if n == (1 << e):
        return e*UNIT, e*UNIT
    # Track the normalized mantissa by outward-rounded integer squaring.
    p = 4*BITS + e
    one = 1 << p
    lo = hi = n << (p-e)
    prefix = e
    for i in range(BITS):
        lo = lo*lo // one
        hi = -((-hi*hi) // one)
        if lo >= 2*one:
            prefix = prefix*2 + 1
            lo //= 2
            hi = (hi+1)//2
        elif hi < 2*one:
            prefix *= 2
        else:
            # A near-tie is harmless: retain the already certified prefix.
            return prefix << (BITS-i), (prefix+1) << (BITS-i)
    return prefix, prefix+1


def optimize(blocks, a):
    """Exact integer bounds for B_a^2, via two budgeted frontier DPs."""
    if not blocks or type(a) is not int or a < 1:
        raise ValueError("need blocks and positive precision")
    if any(b.content is None for b in blocks) or sum(b.content for b in blocks) >= a:
        return {"zero": True, "squares_exist": True}
    sq = any(b.content > 0 for b in blocks) or all(b.factors[0][0] > 0 for b in blocks)
    choices = [[(s, r, log_interval(r)) for s, r in b.options(a)] for b in blocks]

    def run(which):
        state = {0: (0, ())}
        for options in choices:
            layer = {}
            for cost, (score, path) in state.items():
                for s, r, ends in options:
                    t = cost+s
                    if t >= a:
                        break
                    val = score + ends[which]**2
                    if t not in layer or layer[t][0] < val:
                        layer[t] = val, path+((s, r),)
            state, best = {}, -1
            for cost in sorted(layer):
                if layer[cost][0] > best:
                    state[cost] = layer[cost]
                    best = layer[cost][0]
        return max(state.values())

    low, path = run(0)
    high, _ = run(1)
    return dict(zero=False, squares_exist=sq, numerator_bounds=[low, high],
                denominator=UNIT**2, allocation_and_ranks=path,
                B_approx=isqrt(low)/UNIT)

def exact4(*dims):
    """Least number of integral multilinear squares modulo four."""
    if any(type(i) is not int or i < 1 for i in dims):
        raise ValueError("positive block lengths required")
    d, m, t, *_ = sorted((*dims, 1, 1, 1), reverse=True)
    if m == 1:
        return d
    if m == 2:
        return d + d % 2
    if m == 3 and d % 4 == 1 and t == 1:
        return d+2
    return d + (-d) % 4


def star(x, y, r):
    """Formula (1) of FourEight. Lowest coordinate is the pivot."""
    a, b = x.bit_count() & 1, y.bit_count() & 1
    z = a*y ^ b*x ^ (a*b)
    flip = ((x & y).bit_count() ^ z) & 1
    return z ^ (flip*((1 << r)-1))


def compose4(dims, words):
    """Evaluate the optimal multilinear map on parity bits, one word per block.

    This returns the output parities. To obtain integral coefficients,
    call it on tuples of coordinate words and use the output bits as 0/1.
    """
    r = exact4(*dims)
    if len(dims) != len(words) or any(type(w) is not int or w < 0 or w.bit_length() > n
                                     for w, n in zip(words, dims)):
        raise ValueError("word outside input format")
    if not all(words):
        return 0
    pairs = sorted(((n, w) for n, w in zip(dims, words) if n != 1),
                   key=lambda pair: -pair[0])  # tie order must not depend on the bits
    if not pairs:
        return 1
    (d, z), *tail = pairs
    if not tail:
        return z
    if tail[0][0] == 2:
        even = ((1 << r)-1)//3
        for _, y in tail:
            swap = ((z & even) << 1) | ((z >> 1) & even)
            z = (y & 1)*z ^ (y >> 1)*swap
        return z
    if r % 4:
        y = tail[0][1]
        front = (1 << (d-1))-1
        return star(z & front, y, d-1) | ((z >> (d-1))*y << (d-1))
    for _, y in tail:
        z = star(z, y, r)
    return z


def basis_test(dims):
    """Independently expand via the coefficient table, not the fast evaluator."""
    r = exact4(*dims)
    ix = [range(n) for n in dims]
    table = {js: compose4(dims, [1 << j for j in js]) for js in product(*ix)}
    if max(table.values()).bit_length() > r:
        raise ArithmeticError("output too long")
    count = 0
    tests = [[*combinations(axis, 1), *combinations(axis, 2)] for axis in ix]
    for supports in product(*tests):
        expect, z = 1, 0
        words = [sum(1 << j for j in s) for s in supports]
        for s in supports:
            expect *= len(s)
        for js in product(*supports):
            z ^= table[js]
        if z != compose4(dims, words) or (z.bit_count()-expect) % 4:
            raise ArithmeticError((dims, supports, z, expect))
        count += 1
    return dict(dimensions=dims, length=r, entries=len(table), basis_tests=count)


def demo():
    # One change of basis folds a pure diagonal layer into the mixed terms.
    diag = Block.diagonal((0, 1), (2, 1), (4, 1))
    check = Block.form([[1, 2, 0], [0, 5, 8], [0, 0, 20]])
    if diag != check or smith_bits([[0, 3], [3, 2]]) != (0, 0):
        raise ArithmeticError("Smith sanity check")
    M = 64
    # Use M*M-M instead of M*M additional coordinates here so that
    # the cumulative rank is EXACTLY M^2, not M^2+M as in Dyadic.
    v = Block.diagonal((0, M), (1, M*M-M))
    paper = Block.diagonal((0, M), (1, M*M))
    stair = [optimize([v, v], a) for a in range(1, 6)]
    for s, t in zip(stair, (0, 1, 4, 5, 8)):
        if s["numerator_bounds"] != [t*36*UNIT*UNIT]*2:
            raise ArithmeticError("unexpected score")
    return {
        "meaning": "bounds are for B_a squared, not exact finite lengths",
        "rank_example_M": M,
        "staircase_rank_M_or_M_squared": stair,
        "paper_rank_M_or_M_squared_plus_M": [optimize([paper, paper], a) for a in range(1,6)],
        "mod_four": [basis_test(d) for d in
                     [(), (1, 1), (2, 5, 2), (5, 3), (5, 3, 2), (3, 1, 5), (12, 12)]],
        "nonsquare_example": optimize([Block.form([[0, 1], [0, 0]])], 4),
    }


if __name__ == "__main__":
    print(json.dumps(demo(), indent=2))
