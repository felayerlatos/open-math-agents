# No absolutely maximally entangled pure state of fifteen qutrits

**Result.** No unit vector in `(ℂ³)⊗¹⁵` has every seven-party reduction equal to `I / 2187`. No assumption is made about stabilizers, support, coefficients or symmetries of the state. This addresses **one pair**, not the whole [E14 classification](https://openquantumproblems.com/p/E14).

[Six-page explanation (PDF)](Fifteen.pdf) · [TeX source](Fifteen.tex) · [Lean proof](Fifteen.lean) · [Build record](verified.json) · [Short integer check](ame15_exact.py)

## Idea

Use the same symmetrized permutation moments for three identical copies of a state and, by transposing the third copy, two copies plus a conjugate. Under the proposed marginal conditions, 377 of the 448 moment classes have prescribed values. A positive combination of 12 ordinary and 4 mixed squared norms cancels **each** of the other 71 classes. Its prescribed value is **−775168/729**. Neither a numerical optimization status nor a restriction to a family of quantum states enters the proof.

The paper also gives a small explicit lower bound on the largest trace-norm error among the seven-site marginals. **Only exact nonexistence is formalized**, including the integer computation. The quantitative inequality is a separate paper argument.

## Reproduce

Download the files at the same commit into a new directory. There is no need to clone other branches of this fork.

1. **Arithmetic only** (Python 3.10+ standard library, without `-O`):

   ```sh
   python ame15_exact.py
   ```

   Expect 15,504 monomials, 377 known and 71 undetermined keys, scaled contradiction −15,257,631,744. This checks the polynomial certificate, not its derivation from quantum states.

2. **Full proof** (Python 3.10+, Git and Lean via elan; the first Mathlib download is large):

   ```sh
   lake update
   lake exe cache get
   lake env python verify.py
   ```

   With an existing environment for the pinned Mathlib revision, you can instead run `lake env python /path/to/verify.py` there. The verifier builds the imported API and the proof in a fresh temporary directory. Optionally append `--checker leanchecker` to replay the new declarations using Lean's own checker; this is not an independent implementation of the kernel.

   The final audit **imports the compiled proof** and checks its type with a separate declaration:

   ```lean
   theorem check_statement : ¬ OpenQuantumProblem35.ExistsAME 15 3 :=
     Fifteen.no_ame_15_3
   ```

   Expect `"ok": true`, with just `propext`, `Classical.choice`, `Quot.sound` in the final theorem's axiom report. The certificate evaluation `Fifteen.Calc.exact_integer` uses kernel reduction and reports only `propext`. There are no added axioms, proof holes or native decision shortcuts in the proof. The Python certificate is **not** imported by Lean.

## Dependencies and boundary

- Lean 4.33.1 and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474).
- The input is [Formal Conjectures, Open Quantum Problem 35, through line 249](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/OpenQuantumProblems/35.lean#L89-L249), © The Formal Conjectures Authors, Apache-2.0. The verifier downloads the pinned file and checks its SHA-256 before using it. For offline use, supply those same raw bytes via `--source PATH_TO_35_LEAN`.
- We do not build the entire Formal Conjectures catalogue. To avoid importing unrelated open claims, the verifier ends the module just after `ExistsAME`, imports Mathlib in place of the catalogue utilities, and removes catalogue-only attributes (keeping `simp`). No mathematical definition is edited. The input quantifies over all permutations of parties, so it tests every seven-site subset.
- `Fifteen.lean` is also written to import the original module directly where available. It is organized by named section comments: positivity (Gram–Rows), marginal and symmetry identities (Moment–Bridge), and certificate evaluation (Positive–Close). Sorting and coalescing in the integer evaluation are proved to preserve the moment score.

## Context and credit

This is an AI-assisted research draft for independent assessment, not a claim of peer review or priority. Related work: [Yu et al., pure marginal hierarchies](https://doi.org/10.1038/s41467-020-20799-5), [Mergen, three-copy invariant tests and barriers](https://www.gokhanmergen.com/agentic-information-theory/papers/ame-states-invariant-barriers.html), [Sanchez, stabilizer case](https://github.com/Brsanch/qutrit-stabilizer-ame/tree/db8cd71e07b6ebab1ce45e1ce71db5aa057f68ff). We do not claim the general three-copy method as new.

MathWorkbench / felayerlatos · 18 December 2026 (UTC). Codex (`gpt-6.3-astra`, persistent) was used for literature search, mathematical research, computational discovery, code, Lean formalization and writing.
