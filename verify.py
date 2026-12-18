"""Replay in a fresh build directory, using the Mathlib environment from Lake."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
from urllib.request import urlopen
import json
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
REV = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
API = "FormalConjectures/OpenQuantumProblems/35"
URL = f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{REV}/{API}.lean"
SHA = "aa0b53bcd35236a5b35528f259aa4078d0bf6807a06b9e7494e2ee447e505d51"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
NAME = "Fifteen.no_ame_15_3"
AUDIT = """import Fifteen
theorem check_statement : ¬ OpenQuantumProblem35.ExistsAME 15 3 :=
  Fifteen.no_ame_15_3
#check Fifteen.no_ame_15_3
#print axioms Fifteen.Calc.exact_integer
#print axioms Fifteen.no_ame_15_3
#print axioms check_statement
"""


def prefix(path):
    if path:
        b = path.read_bytes()
    else:
        with urlopen(URL, timeout=45) as r:
            b = r.read()
    if sha256(b).hexdigest() != SHA:
        raise ValueError(f"not the pinned {API}.lean (use the original LF bytes)")
    part, stop, _ = b.decode("utf8").partition(
        "/-- No absolutely maximally entangled state exists in local dimension")
    if not stop or "def ExistsAME" not in part or "sorry" in part:
        raise ValueError("unexpected upstream boundary")
    part = part.replace("public import FormalConjecturesUtil", "public import Mathlib")
    part = re.sub(r"^@\[simp, category [^]]*\]\n", "@[simp]\n", part, flags=re.M)
    part = re.sub(r"^@\[category [^]]*\]\n", "", part, flags=re.M)
    return (part + "\nend OpenQuantumProblem35\n").encode("utf8")


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--source", type=Path, help="local raw 35.lean, for offline runs")
    p.add_argument("--lean", default="lean", help="Lean binary in a Mathlib environment")
    p.add_argument("--checker", help="optional path or name of the leanchecker binary")
    args = p.parse_args()
    version = subprocess.check_output([args.lean, "--version"], text=True).strip()
    if "version 4.33.1," not in version:
        raise RuntimeError("expected Lean 4.33.1; got " + version)
    entries = [Path(i).resolve() for i in os.environ.get("LEAN_PATH", "").split(os.pathsep) if i]
    if not entries:
        raise RuntimeError("use lake env python verify.py")
    lib = next((i for i in entries if (i / "Mathlib.olean").is_file()), None)
    if lib is None:
        raise RuntimeError("Mathlib.olean missing: run lake exe cache get")
    head = subprocess.check_output(["git", "-C", str(lib), "rev-parse", "HEAD"], text=True).strip()
    if head != MATHLIB:
        raise RuntimeError("unexpected mathlib revision " + head)
    raw = (ROOT / "Fifteen.lean").read_bytes().replace(b"\r\n", b"\n")
    api = prefix(args.source)
    report = dict(version=version, mathlib=head, formal_conjectures=REV,
                  upstream_sha256=SHA, prefix_sha256=sha256(api).hexdigest(),
                  proof_sha256=sha256(raw).hexdigest(), proof_bytes=len(raw), steps=[])
    with TemporaryDirectory(prefix="ame15-") as d:
        tmp = Path(d)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [tmp, *entries])),
                   LEAN_NUM_THREADS="3")

        def run(tag, cmd):
            start = monotonic()
            r = subprocess.run(cmd, cwd=tmp, env=env, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT)
            s = r.stdout.decode("utf8", errors="replace").strip()
            if r.returncode or "error:" in s or "warning:" in s:
                raise RuntimeError(f"{tag} (exit {r.returncode}):\n{s}")
            report["steps"].append(dict(name=tag, exit=r.returncode,
                                        seconds=round(monotonic()-start, 3),
                                        messages=s.splitlines()))
            return s

        for name, src in [(API, api), ("Fifteen", raw), ("Audit", AUDIT.encode())]:
            path = tmp / (name + ".lean")
            path.parent.mkdir(exist_ok=True, parents=True)
            path.write_bytes(src)
            opts = [] if name == "Audit" else ["-o", name + ".olean"]
            out = run(name, [args.lean, "-j3", "-s", "32768", *opts, name + ".lean"])
        for name, axioms in [("Fifteen.Calc.exact_integer", "propext"),
                             (NAME, "propext, Classical.choice, Quot.sound"),
                             ("check_statement", "propext, Classical.choice, Quot.sound")]:
            if f"'{name}' depends on axioms: [{axioms}]" not in out.splitlines():
                raise RuntimeError("unexpected axiom report:\n" + out)
        if args.checker:
            run("leanchecker", [args.checker, "-v", "Fifteen"])
    print(json.dumps(dict(report, ok=True), ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
