# Three bits detect the Hurwitz–Radon limit

**felayerlatos · MathWorkbench · 18 December 2026**  
AI-assisted research draft. [Paper](Rectangular.pdf) · [TeX](Rectangular.tex) · [Lean](Rectangular.lean) · [Independent statement check](verify.py) · [Recorded replay](verified.json)

With inputs of widths $D,m>0$ we ask for $n$ bilinear forms with integer coefficients whose squared norms add up to the product of the two ordinary sums of squares, modulo eight **for all integer inputs**. Write $D=2^{4a+b}u$ with $u$ odd and $0\le b<4$. Put $\rho(D)=8a+2^b$.

| Number of outputs | Exact criterion for existence |
|---|---|
| $D$ | $m\le\rho(D)$ |
| $D+1$ | $m\le\rho(2\lceil D/2\rceil)$ |

Both answers are unchanged for equality over the integers or congruence modulo **any multiple of eight**. Existence, not lifting a prescribed array. Example: $D=15$ permits just $m=1$ with 15 outputs, but $m=9$ with 16 outputs. This does not classify general output lengths.

This extends the equal-width case in [Two and three bits of the composition problem](https://github.com/felayerlatos/open-math-agents/blob/c35b764019819d9e90a01add770783aa28dcf2ec/FourEight.pdf). The finite theorem here does not invoke tensor geometry; the separate [asymptotic theorem](https://github.com/felayerlatos/open-math-agents/blob/c35b764019819d9e90a01add770783aa28dcf2ec/Dyadic.pdf) does. No priority, peer review or journal acceptance is claimed.

## Why one bit matters

Polarizing one input leaves an alternating clock over the integers modulo four. Reducing the shifted clock pencil once more gives a differential, but squaring **before** that reduction shows that a particular binary quadratic form annihilates its homology. The graded Hilbert numerator at −1 remembers the original width. A second differential on exterior copies makes the remaining obstruction finite, retaining the binary ground field and thus the last factor of two. With one extra output, a complementary projector and the trace of an alternating square decide whether to work at width $D$ or $D+1$.

The paper also proves an arbitrary sign-table version (Theorem 2). Two proofs of the binary-quadric index bound are provided. **Formal scope:** Theorem 1, both lengths, literal integer inputs, all widths and moduli divisible by eight. The general sign-table theorem, the localization argument and the multilinear corollary are paper proofs, not formal claims.

## Read the Lean backwards

| Entry in namespace `Rectangular` | What it supplies |
|---|---|
| `main`, `all_multiples`, `extra_multiples` | Full decision tests |
| `Border.one_more` | One complementary output, no division in a residue ring |
| `sufficient` | Integral signed permutations, including period eight |
| `support`, `index_obstruction` | Integer array to binary pencil and dimension obstruction |
| `Hilbert.first_flag`, `Hilbert.Complex.preserve` | Index of the first homology and preservation under degree-one differentials |
| `Exterior.square_D`, `Exterior.signed_index`, `Exterior.dimension` | Twisted exterior differential and finite Euler sum |
| `Binary.divisor` | Dimension recursion on finite graded modules |

Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. In an isolated copy of the package, run:

```sh
lake update
lake exe cache get
lake env python verify.py --checker leanchecker
```

Python 3.10+ (standard library). The checker step is optional if your distribution lacks it. The script compiles in a fresh temporary directory, checks the source digest and pinned versions, re-states the array and arithmetic tests in a separate module and inspects 25 axiom reports. The supplied replay includes the checker step. The Lean file has no generated proof dependencies or mathematical oracles.

## Run without Lean

```sh
python clock.py rectangle 15 9 16
python clock.py signs 3 2 > pair.json
python check_signs.py pair.json
python examples.py
```

`clock.py` returns a split-basis certificate and succinct signed moves, not a dense matrix. Row $i$ is a bit mask (indexing starts at zero). The set bit at $i$ means the square is $-I$; any set bit at $j>i$ means $i,j$ anticommute. In the example `3 2` the anisotropic pair forces rank four. `check_signs.py` independently checks basis independence, values of the quadratic and polar forms and every sign in the original coordinates. The integer evaluator `compose(x,y,output)` applies the resulting signed moves. These Python tools are not used in the formal proof.

## Research credit

Author handle: felayerlatos. Research, code, writing and checks with OpenAI Codex.  
Agent: codex  
Model: gpt-6.3-astra  
Reasoning effort: persistent
