"""Binary sign tables: sharp rank certificate, succinct witnesses and integer products.

Row i is an integer bit mask; bits below i must be zero. A set bit j
means a negative square (i=j) or a negative commutation sign (i<j).
Witness i maps a basis vector at x to (-1)^popcount(mask & x) times
the basis vector at x XOR shift. No exponential array is built.
"""
import argparse
import json
from itertools import combinations


def check_rows(rows):
    r = len(rows)
    if any(type(a) is not int or not 0 <= a < 1 << r or (a & ((1 << i)-1))
           for i, a in enumerate(rows)):
        raise ValueError("expected nonnegative upper triangular r-bit rows")
    return r


def parity(x):
    return x.bit_count() % 2


def quad(rows, x):
    ans = 0
    z = x
    while z:
        i = (z & -z).bit_length() - 1
        ans ^= parity(rows[i] & x)
        z &= z-1
    return ans


def split(rows):
    """Return pairs [u,v] for xy, then anisotropic basis and zero directions."""
    r = check_rows(rows)
    q = lambda x: quad(rows, x)
    polar = lambda x,y: q(x) ^ q(y) ^ q(x ^ y)
    H, Z = [], []
    basis = [1 << i for i in range(r)]
    while basis:
        # A zero is one of the current vectors, a pair sum, or the first
        # triple sum (when all individual and all pair values are one).
        pick = next((G for k in (1,2) for G in combinations(range(len(basis)), k)
                     if not q(basis[G[0]] if k == 1 else basis[G[0]] ^ basis[G[1]])), None)
        if pick is None:
            if len(basis) <= 2:
                break
            pick = (0,1,2)
        u = 0
        for i in pick:
            u ^= basis[i]
        basis.pop(pick[0])
        j = next((j for j,v in enumerate(basis) if polar(u,v)), None)
        if j is None:
            Z.append(u)
        else:
            v = basis.pop(j)
            v ^= u if q(v) else 0
            H.append([u,v])
            basis = [x ^ (u if polar(x,v) else 0) ^ (v if polar(x,u) else 0)
                     for x in basis]
    return H, basis, Z


def inverse(columns):
    # Row k carries the pivot vector whose highest bit is k and its coordinates.
    piv = {}
    for i, x in enumerate(columns):
        a = 1 << i
        while x:
            k = x.bit_length()-1
            if k not in piv:
                piv[k] = x, a
                break
            x ^= piv[k][0]
            a ^= piv[k][1]
        else:
            raise ValueError("dependent split basis")
    ans = []
    for i in range(len(columns)):
        x, a = 1 << i, 0
        while x:
            b, c = piv[x.bit_length()-1]
            x, a = x ^ b, a ^ c
        ans.append(a)
    return ans


def certificate(rows):
    H, A, Z = split(rows)
    h, e = len(H), len(A)
    # Order: partners v, anisotropic vectors, singular u, radical zeros.
    # q = sum u_i v_i + q_aniso. Put the v_i on the right.
    coord = inverse([v for u,v in H] + A + [u for u,v in H] + Z)
    n = h + e
    pairs = []
    for a in coord:
        shift = a & ((1 << n)-1)
        mask = (a >> n) & ((1 << h)-1)
        mask |= a & (((1 << e)-1) << h)
        if e == 2:
            mask ^= ((a >> h) & 1) << (h+1)
        pairs.append([shift, mask])
    return dict(rows=list(rows), hyperbolic=H, anisotropic=A, zero=Z,
                log2_min=n, min_rank=1 << n, moves=pairs)


def width(d, output):
    if type(d) is not int or d <= 0 or output not in (d, d+1):
        raise ValueError("positive input and either D or D+1 outputs required")
    return d + (d % 2 if output != d else 0)


def limit(d, output):
    w = width(d, output)
    v = (w & -w).bit_length() - 1
    return 8*(v//4) + (1 << (v%4))


def negative(r):
    if r < 0:
        raise ValueError("nonnegative number of generators required")
    return [(1 << r) - (1 << i) for i in range(r)]


def formula(d, m, output):
    if type(m) is not int or m <= 0:
        raise ValueError("positive width required")
    n = limit(d, output)
    ans = dict(D=d, m=m, outputs=output, maximum_m=n, possible=m <= n)
    if m <= n:
        proof = certificate(negative(m-1))
        w = width(d, output)
        copies, rem = divmod(w, proof["min_rank"])
        if rem:
            raise ArithmeticError("internal inconsistency in period computation")
        ans.update(block=proof, copies=copies, input_pad=w-d, output_pad=output-w)
    return ans


def compose(x, y, output):
    """Evaluate one exact identity; coordinates ordered by consecutive copies."""
    info = formula(len(x), len(y), output)
    if not info["possible"]:
        raise ValueError("no formula, even modulo eight")
    moves = info["block"]["moves"]
    padded = list(x) + [0]*info["input_pad"]
    result = [v*y[0] for v in padded]
    for j, (shift, mask) in enumerate(moves, 1):
        for i, value in enumerate(padded):
            result[i ^ shift] += (-1 if parity(i & mask) else 1) * value * y[j]
    return result + [0]*info["output_pad"]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    cmd = p.add_subparsers(dest="mode", required=True)
    sig = cmd.add_parser("signs")
    sig.add_argument("rows", nargs="*", type=lambda x: int(x, 0))
    rect = cmd.add_parser("rectangle")
    for arg in ("D","m","output"):
        rect.add_argument(arg, type=int)
    a = p.parse_args()
    data = certificate(a.rows) if a.mode == "signs" else formula(a.D, a.m, a.output)
    print(json.dumps(data, indent=2))


if __name__ == "__main__":
    main()
