"""Check the rectangular theorem in a fresh directory. Run in a pinned Lake environment."""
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
FILES = {"Rectangular": "09dc5b95f7261cc9ca896733892d23cf05e5a4dcf2bf2bb8c5e6f248b5a6fd1d"}
NAMES = """Rectangular.slice_gram
Rectangular.necessary
Rectangular.support
Rectangular.sufficient
Rectangular.Hilbert.regular
Rectangular.Hilbert.Complex.preserve
Rectangular.Hilbert.first_flag
Rectangular.Binary.divisor
Rectangular.Exterior.square_D
Rectangular.Exterior.dimension
Rectangular.index_obstruction
Rectangular.matrix_divisibility
Rectangular.rectangular
Rectangular.exact_iff
Rectangular.three_bits
Rectangular.all_multiples
Rectangular.Border.one_more
Rectangular.extra
Rectangular.extra_iff
Rectangular.extra_multiples
Rectangular.hurwitz_radon
Rectangular.hurwitz_radon_extra
Rectangular.main
audit_limit
audit_integral
""".split()

AUDIT = """import Rectangular

def check (d : ℤ) (a b c : ℕ) : Prop :=
  ∃ A : Fin c → Fin a → Fin b → ℤ,
    ∀ (x : Fin a → ℤ) (y : Fin b → ℤ),
      d ∣ (∑ k, (∑ i, ∑ j, A k i j * x i * y j)^2) -
          (∑ i, x i^2)*(∑ j, y j^2)

def limit (n : ℕ) : ℕ :=
  let v := n.factorization 2
  8 * (v/4) + 2^(v%4)

theorem audit_limit (D m : ℕ) (h : 0 < D) (d : ℤ) (hd : 8 ∣ d) :
    (check d D m D ↔ m ≤ limit D) ∧
    (check d D m (D+1) ↔ m ≤ limit (2*((D+1)/2))) := by
  exact ⟨(Rectangular.all_multiples hd D m).trans
    ((Rectangular.three_bits D m).symm.trans (Rectangular.hurwitz_radon D m h)),
    (Rectangular.extra_multiples hd D m).trans
    ((Rectangular.extra_iff D m).symm.trans (Rectangular.hurwitz_radon_extra D m h))⟩

theorem audit_integral (D m n : ℕ) (h : n = D ∨ n = D+1) :
    check 8 D m n ↔
    ∃ A : Fin n → Fin D → Fin m → ℤ,
    ∀ (x : Fin D → ℤ) (y : Fin m → ℤ),
      (∑ k, (∑ i, ∑ j, A k i j * x i * y j)^2) =
      (∑ i, x i^2)*(∑ j, y j^2) := by
  rcases h with h|h <;> subst n
  · exact Rectangular.three_bits D m
  · exact Rectangular.extra_iff D m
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
    with TemporaryDirectory(prefix="rectangular-") as d:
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
