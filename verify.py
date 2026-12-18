"""Check both papers' Lean files in a fresh directory. Run in a pinned Lake environment."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import json
import os
import re
import subprocess

ROOT = Path(__file__).resolve().parent
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
FILES = {
    "FourEight": "51061e0aa53f326d164c5448a3a0a064e5bc31eb2790d9b1d5360ec78ecb1c9c",
    "Dyadic": "3c437ea49c50d255a5cdd359fafe51865083fa7fc6f842afe4dfe0b0778bfa16",
}
NAMES = """Four.product_q
Four.equal_even
Four.equal_size
Four.one_even
Four.one_odd
Four.unit_pair
Four.two_forbidden
Four.Binary.at_three
Four.to_table
Four.exact_two
Four.exact_square
Four.exact_many
Four.exact_one
Four.exact_empty
Eight.avoid
Eight.algebra
Eight.Unital.pentagon
Eight.Unital.find_pair
Eight.limit
Eight.integral8
Eight.mod_eight_iff
Eight.detects_integral
Eight.sharp
BitCost.full_polar
BitCost.survive
BitCost.extract
BitCost.lifted_wires
BitCost.wire_eq
BitCost.common_matrix
BitCost.four_lower
BitCost.energy
BitCost.ac_even
BitCost.xor_mod_four
BitCost.foldX_mod_four
BitCost.twice_product
BitCost.low_bit
BitCost.truncate
BitCost.truncated_norms
BitCost.price_lower
audit_eight
audit_four
""".split()

AUDIT = """import FourEight
import Dyadic

theorem audit_eight {d : ℕ} (hd : 0 < d) :
    (∃ C : Fin d → Fin d → Fin d → ℤ, ∀ x y : Fin d → ℤ,
      (8 : ℤ) ∣ (∑ k, (∑ i, ∑ j, C k i j * x i * y j)^2) -
                 (∑ i, x i^2) * (∑ j, y j^2)) ↔
    d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 :=
  Eight.mod_eight_iff hd

theorem audit_four {d : ℕ} (hd : 3 ≤ d) :
    IsLeast {r : ℕ | ∃ C : Fin r → Fin d → Fin d → ℤ, ∀ x y : Fin d → ℤ,
      (4 : ℤ) ∣ (∑ k, (∑ i, ∑ j, C k i j * x i * y j)^2) -
                 (∑ i, x i^2) * (∑ j, y j^2)} (4*((d+3)/4)) :=
  Four.exact_square hd
""" + "".join(f"#print axioms {name}\n" for name in NAMES)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--checker", help="optional leanchecker binary")
    args = parser.parse_args()
    version = subprocess.check_output([args.lean, "--version"], text=True).strip()
    if "version 4.33.1," not in version:
        raise RuntimeError("expected Lean 4.33.1, got " + version)
    paths = [Path(i).resolve() for i in os.environ.get("LEAN_PATH", "").split(os.pathsep) if i]
    lib = next((i for i in paths if (i / "Mathlib.olean").is_file()), None)
    if lib is None:
        raise RuntimeError("use lake env python verify.py after fetching Mathlib")
    head = subprocess.check_output(["git", "-C", str(lib), "rev-parse", "HEAD"], text=True).strip()
    if head != MATHLIB:
        raise RuntimeError("unexpected Mathlib revision " + head)
    report = dict(version=version, mathlib=head, files={}, steps=[])
    with TemporaryDirectory(prefix="precision-") as d:
        tmp = Path(d)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [tmp, *paths])),
                   LEAN_NUM_THREADS="3")

        def run(tag, cmd):
            start = monotonic()
            r = subprocess.run(cmd, cwd=tmp, env=env, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT)
            s = r.stdout.decode("utf8", errors="replace").strip()
            if r.returncode or "warning:" in s or "error:" in s:
                raise RuntimeError(f"{tag}: exit {r.returncode}\n{s}")
            report["steps"].append(dict(name=tag, exit=r.returncode,
                                        seconds=round(monotonic()-start, 3),
                                        messages=s.splitlines()))
            return s

        flags = [args.lean, "-j3", "-s", "32768"]
        for m, expected in FILES.items():
            data = (ROOT / (m + ".lean")).read_bytes().replace(b"\r\n", b"\n")
            if sha256(data).hexdigest() != expected:
                raise ValueError(f"unexpected {m} source")
            report["files"][m] = dict(sha256=expected, bytes=len(data))
            (tmp / (m + ".lean")).write_bytes(data)
            run(m, [*flags, "-o", m + ".olean", m + ".lean"])
        (tmp / "Audit.lean").write_bytes(AUDIT.encode())
        out = run("Audit", [*flags, "Audit.lean"])
        for name in NAMES:
            line = next((L for L in out.splitlines() if L.startswith(f"'{name}' ")), "")
            if line == f"'{name}' does not depend on any axioms":
                continue
            m = re.fullmatch(r"'.*' depends on axioms: \[(.*)\]", line)
            if m is None or not set(m[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}:
                raise RuntimeError(f"unexpected axiom report for {name}: {line}")
        if args.checker:
            for module in FILES:
                run("replay " + module, [args.checker, "-v", module])
    print(json.dumps(dict(report, ok=True), ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
