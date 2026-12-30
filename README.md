# ColdHarvest Lean proofs

Each result has a short challenge file that imports only Mathlib. The solution proves the
same statements. The longer proof lives in its own module.

| Problem | Statements | Solution | Proof | More |
| --- | --- | --- | --- | --- |
| Ben Green, Problem 56 | [Challenge](Challenge/Green56.lean) | [Solution](Solution/Green56.lean) | [Green56.lean](Green56.lean) | [Palomar](metadata/green_56/formalization.yaml) |
| Averages of clipped gradients | [Challenge](Challenge/Clipping.lean) | the same file as the proof | [Clipping.lean](Clipping.lean) | [Paper](https://hexagonmath.org/2612.11870) |

## Green's Problem 56

**No exponent works for all primes, even for $s = 2$.** In
[“Bounds for the inverse theorem for Gowers norms”](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.56),
Green states the Polynomial Gowers Inverse Conjecture. He writes the exponent as $O_s(1)$,
which suggests it depends only on $s$.
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/280e5a84ca27025aa43f8cc96d3ff972b7f4a3d6/FormalConjectures/GreensOpenProblems/56.lean)
states this reading as `green_56`.

For a prime $p > s$, take a function on $\mathbb F_p^n$ bounded in absolute value by one.
Suppose its $U^{s+1}$ norm is at least $\delta > 0$. The conjecture asks for a polynomial
phase of degree at most $s$ whose correlation with the function is at least $c\delta^C$.
Can we choose $C$ using only $s$, even if the positive constant $c$ may depend on both
$s$ and $p$?

The three theorems in `ColdHarvest.Green56` give the answer.

| Theorem | Result |
| --- | --- |
| `green_56_false` | The exact negation of `green_56`. |
| `green_56_s_two_false` | No such $C$ works for all odd primes when $s = 2$. |
| `green_56_example` | The exact eighth power of the $U^3$ norm and the maximum quadratic correlation of `digitFun`. |

We follow Formal Conjectures in reading a “form of degree $s$” as a polynomial of total
degree at most $s$. A constant term is allowed. Lean states the norm bound by raising
both sides to the power $2^{s+1}$.

### Why the exponent must grow

Let $p \ge 5$ be prime, $L = \lfloor\sqrt p\rfloor$ and $m \ge 1$. Write the input as
two vectors $x,y$ of length $m$. Represent each coordinate of $x$ by an integer from
$0$ to $p-1$. If any of them is at least $L^2$, set the function to zero. Otherwise write
$x = u + Lv$ in base $L$ coordinate by coordinate.
Set $f_m(x,y) = \exp(2\pi i\,v\cdot y/p)$. Encoding a map by characters is
standard. See Green and Tao, [arXiv:0906.3100](https://arxiv.org/abs/0906.3100).

Counting cubes in the graph of $x \mapsto v$ gives the norm. The zero polynomial attains
the maximum correlation $M_2$ among all quadratic phases, including those with mixed terms.

$$
\lVert f_m\rVert_{U^3}^8 =
\left(\frac{L^2(L^2+2)}{3p^2}\right)^{2m},
\qquad M_2(f_m) = (L/p)^m.
$$

Write the norm as $\alpha_p^m$. As $p$ grows, $\alpha_p$ tends to $3^{-1/4}$ and $L/p$
tends to zero. For any proposed $C$, choose a prime with $L/p < \alpha_p^C$. Keep that
prime fixed and let $m$ grow. The ratio $M_2(f_m)/\lVert f_m\rVert_{U^3}^C$ tends to
zero, defeating every positive $c$ at that prime.

In fact, the exponent must grow at least as fast as a positive constant times $\log p$.
The [written proof](https://coldharvest.io/run/254) derives this rate from the exact values.
Lean proves the exact values and the failure of a uniform exponent. The logarithmic bound
is not a separate Lean theorem.

### What remains open

This leaves a different question when we fix $p$ before choosing the exponent and allow
$C$ to depend on $p$. Formal Conjectures lists this version for $s \ge 3$ as
`green_56.variants.fixed_prime`. Green's 2023 update counts bounds of this kind as
polynomially effective, so he may well intend this version.

- For $s = 2$, Gowers, Green, Manners and Tao proved a bound with exponent $O(p^3)$
  ([arXiv:2404.02244](https://arxiv.org/abs/2404.02244)).
- For $s = 3$, see Green and Peluse ([arXiv:2612.13906](https://arxiv.org/abs/2612.13906)).
- For $s \ge 4$, the fixed-prime question remains open.

Searches through December 26, 2026 found no earlier statement of the result about uniform
exponents. The searches were not exhaustive. Specialists may know the result.

## Checking the proofs

The project pins Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`.

```sh
lake exe cache get
lake build
scripts/comparator.sh comparator/green_56.json
```

The three `sorry` proofs in the challenge are intentional. The comparator requires
[bubblewrap](https://github.com/containers/bubblewrap). It compares the statements, checks
that the solution uses only `propext`, `Classical.choice` and `Quot.sound`, and runs
Lean's kernel, NanoDa and con-ron.

## Origin and credits

[ColdHarvest run 254](https://coldharvest.io/run/254) dates to December 26, 2026.
Chris Ozols directed the work and is the human author and maintainer. GPT-6.3 Astra
produced the answer, the written proof and the Lean proof. Claude Opus 5.6 and GPT-6.3
Astra helped with the plain restatement and packaging. There is no paper.

The definitions and conjecture come from the Formal Conjectures source linked above.
The challenge and solution retain its license notice.

**arXiv** math.CO, math.NT · **MSC 2020** 11B30 · **License** [Apache-2.0](LICENSE)

## Averages of clipped gradients

`ClippingUniversality.sharp_clipping_universality` in [Clipping.lean](Clipping.lean) is the main theorem of the
paper [*Averages of clipped gradients can follow any smooth vector field*](https://hexagonmath.org/2612.11870).

Take finitely many smooth functions on $\mathbb R^{d+k}$ whose average is $|z|^2/2$ and whose Hessians
differ from the identity by at most $\rho < 1$. Shorten each gradient to length at most 1, average, and
move against the result. If $k \ge 1$ and $\rho^2 > 4(d-1)(1-\rho)$, this motion can follow every smooth vector
field on the unit ball of $\mathbb R^d \times \{0\}$, up to a constant change of speed: exactly with $8d$ smooth
functions, and with arbitrarily small $C^1$ error with quadratic polynomials. Otherwise some fields can't be
followed.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. Build it with

```
lake exe cache get
lake build Clipping
```

The form of the condition in terms of condition numbers is not part of the Lean proof.

[A separate workflow](.github/workflows/clipping.yml) builds this proof and the next one and runs the comparator on
[clipping.json](comparator/clipping.json) and [clipping_cycles.json](comparator/clipping_cycles.json), against the
statements in [Challenge/Clipping.lean](Challenge/Clipping.lean) and
[Challenge/ClippingCycles.lean](Challenge/ClippingCycles.lean).

### No cycles below the threshold

[ClippingCycles.lean](ClippingCycles.lean) has two theorems from Section 3 of the same paper.

- `ClippingCycles.no_cycles_below_threshold`: if $n \le 2$ or $\rho \le 2\sqrt2 - 2$, the motion in $\mathbb R^n$ has no
  nonconstant periodic orbit.
- `ClippingCycles.no_cycles_condition_number`: the same without any condition on the average, for functions that are
  strongly convex with a common constant and whose Hessians have condition numbers at most $\kappa$, if $n \le 2$ or
  $\kappa < 5 + 4\sqrt2$.

Build it with `lake build ClippingCycles`. The converse is not part of the Lean proof: the paper shows that for $n \ge 3$
and $\rho > 2\sqrt2 - 2$ six quadratic polynomials can give an attracting periodic orbit. The remaining remarks of the
paper are not formalized either.

The questions and the proofs, including both Lean proofs, were found by an AI system, OpenAI GPT-6.3 Astra, with
checks by Claude Opus 5.6.
