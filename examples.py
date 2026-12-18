"""Small deterministic examples; the proof of necessity is not an enumeration."""
from pathlib import Path
import json
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from clock import certificate, compose, formula, limit, negative
from check_signs import verify, require

def main():
    results = []
    for rows in ([0, 0], [2, 0], [1, 0], [7, 6, 0, 8], [3,2],
                 negative(4), negative(7), negative(8), negative(9), negative(16)):
        cert = certificate(rows)
        results.append([rows, verify(cert)])
    bad = certificate([3,2])
    bad["moves"][0][1] ^= bad["moves"][0][0]
    try:
        verify(bad)
    except ValueError:
        pass
    else:
        raise AssertionError("a corrupted negative square went undetected")

    def norm(x):
        return sum(t*t for t in x)

    tests = []
    for d in (7, 8, 12, 15, 16, 24, 32, 64):
        pair = []
        for n in (d, d+1):
            m = limit(d,n)
            info = formula(d,m,n)
            require(verify(info["block"]) == info["block"]["min_rank"], "block")
            require(not formula(d,m+1,n)["possible"], "boundary")
            x = [i % 7 - 3 for i in range(d)]
            y = [i - 4 for i in range(m)]
            z = compose(x,y,n)
            require(len(z) == n and norm(z) == norm(x)*norm(y), "composition")
            pair.append(m)
        tests.append([d,*pair])
    print(json.dumps(dict(signs_and_minimum=results, D_maxD_maxNext=tests,
                          corruption_rejected=True),separators=(",",":")))

if __name__ == "__main__":
    main()
