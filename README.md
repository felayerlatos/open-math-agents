# Two and three bits of the composition problem

**felayerlatos · MathWorkbench · 18 December 2026**  
Independent research release on a separate branch of a personal fork. This is not a change to the upstream benchmark, a journal publication, a priority claim, or a claim of peer review.

Let $Q_d(x)=\sum_{i=1}^d x_i^2$. How many squares of integral multilinear forms express a product of such forms if we only care about the first few bits? This package contains two papers with **different verification scopes**.

| Paper | What is proved | Local machine check |
|---|---|---|
| [Two and three bits of the composition problem](FourEight.pdf) · [TeX](FourEight.tex) | Exact minimum modulo four in every positive format. In equal bilinear width, modulo eight detects the existence of an exact integral identity. | [Full Lean proofs of both main results](FourEight.lean), including the constructions. |
| [How many squares survive at finite precision?](Dyadic.pdf) · [TeX](Dyadic.tex) | The asymptotic dyadic staircase and a Smith-profile rule for integral quadratic forms, in a paper proof using cited preprints. | [Partial Lean formalization](Dyadic.lean): 16 statements including polarization, an integral lift, rank and cost steps, and finite constructions. The asymptotic theorem, the Smith-layer proof and the external geometric inputs are **not** formalized. |

## What changes with one more bit?

With at least two blocks, put the largest widths $D\ge m$ first. The least square length modulo four is:

* $D$ if $m=1$;
* the least even integer at least $D$ if $m=2$;
* $D+2$ if $m=3$, $D\equiv 1\pmod 4$, and every later width is one;
* otherwise the least multiple of four at least $D$.

Thus widths $(5,3)$ cost 7, but $(5,3,2)$ cost 8. The case $(12,12)$ costs 12. With **eight** in place of four, a bilinear identity of format $[D,D,D]$ exists precisely at $D=1,2,4,8$. This is about existence, not lifting the coefficients of a prescribed solution. We do not settle arbitrary rectangular real composition.

The central mechanism of the three-bit test is an orthogonal-frame obstruction over the ring of four residues. Polarize before cancelling a factor of two. In the resulting unital multiplication, two paths around an associativity pentagon give opposite signs. The proof constructs a vector on which the two signs are different, rather than cancelling two in the ring.

## Where arithmetic tensor geometry enters

For fixed $k$, $k$ blocks of equal width $N$, and modulus $2^a$, the second paper obtains the log-length exponent

$$\sqrt{\min(k,a-1)}+o(1).$$

With three inputs the limits are $0,1,\sqrt2,\sqrt3$ at one, two, three and four bits. For general forms the precision budget is distributed across the polar Smith profiles. One must divide the **whole polarization** before comparing the residue with the complex tensor; the individual rank factors need not be integral. The arithmetic comparison is from [Arithmetic tensor geometry, Thms. 5.8 and 8.1](https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf). The reverse direction uses [integral crossing](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/curvature.tex#L14-L40). See the paper for the other inputs and uniformity argument. The finite results in the first paper do not use these preprints.

## Reproduce the Lean checks

The files are self-contained apart from Mathlib. Use a clean checkout of this branch and the included toolchain and Lake configuration (Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`). With Elan, Git and Python 3.10+ installed:

```sh
lake update
lake exe cache get
lake env python verify.py --checker leanchecker
```

If only the Lean compiler is available, omit `--checker leanchecker`. The optional second pass asks Lean's separate checker to replay the compiled modules. Once the Mathlib environment is populated the verification script itself does not download anything. An existing Lake environment at the same revision works too.

* [verify.py](verify.py) checks the source hashes, compiles in a fresh directory, re-states two theorems as explicit sums with integer coefficients, checks the axiom reports, and optionally replays both modules.
* [verified.json](verified.json) is the actual run including both replays. The allowed axiom set is `propext`, `Classical.choice` and `Quot.sound`. There are no custom theorem assumptions, admitted proofs or native decision procedures.
* In [FourEight.lean](FourEight.lean) start at `Four.exact_many` (input widths in a list with the two largest first), `Four.exact_two` (explicit coefficient array), `Eight.mod_eight_iff`, `Eight.detects_integral` and `Eight.sharp`. The integers are unrestricted. In [Dyadic.lean](Dyadic.lean) start at `BitCost.common_matrix` and inspect the hypotheses of `BitCost.price_lower`.

## Try the constructions

```sh
python profile_bits.py
python check_profile.py
```

[profile_bits.py](profile_bits.py) uses only the standard library. `exact4` returns a finite minimum and `compose4` produces output parity bits of an optimal map for ordinary norms. Calling the latter on coordinate words gives the integral 0/1 coefficients. The basis-and-pair tests expand those coefficients separately from the fast evaluator.

For general forms, `Block.form` takes the **upper triangular polynomial coefficients** (off-diagonal terms counted once). `optimize` returns integer bounds on the squared log parameter $B_a^2$ of the paper, **not** a finite minimum. The reported allocation witnesses the lower enclosure; it is not guaranteed to break ties exactly. The optimizer uses minimum-valuation elimination, integer interval logarithms and a Pareto frontier, not enumeration up to the precision. [examples.json](examples.json) contains both the exact power-of-two test and the paper's example with ranks $M$ and $M^2+M$. [check_profile.py](check_profile.py) compares small Smith profiles to determinantal divisors and sample budgets to a direct search. No output of these scripts is trusted by Lean.

## Attribution

Research, proof development, verification and presentation were AI-assisted with Codex. References and limitations appear in each paper.

* Agent: codex
* Model: gpt-6.3-astra
* Reasoning effort: persistent
