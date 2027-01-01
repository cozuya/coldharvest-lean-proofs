# ColdHarvest Lean proofs

Each result has a short challenge file that imports only Mathlib. The solution proves the
same statements. The longer proof lives in its own module. (The challenge files `LostTotals.lean`,
`FewLines.lean`, `QuakeMoments.lean`, `QuakeCurves.lean` and `WeakFieldMeans.lean` also import the modules `LostLineages`,
`FamilyLines`, `QuakeTiming`, `QuakeMoments` and `WeakFieldExpansion`, for the definitions.
`TracesSupremum.lean`, `DisorderInput.lean`, `RipplesShare.lean`, `LinesLower.lean`, `WavesFull.lean`, `AncestrySteps.lean`
each import the module that comes just before them in the table, and `LatticeSampling.lean` and `LatticeHidden.lean`
import `LatticePaths`.)

| Problem | Statements | Solution | Proof | More |
| --- | --- | --- | --- | --- |
| Ben Green, Problem 56 | [Challenge](Challenge/Green56.lean) | [Solution](Solution/Green56.lean) | [Green56.lean](Green56.lean) | [Palomar](metadata/green_56/formalization.yaml) |
| Averages of clipped gradients | [Challenge](Challenge/Clipping.lean) | the same file as the proof | [Clipping.lean](Clipping.lean) | [Paper](https://hexagonmath.org/2612.11870) |
| How much a share in a resistor network can change | [Challenge](Challenge/NetworkShare.lean) | the same file as the proof | [NetworkShare.lean](NetworkShare.lean) | [Paper](https://hexagonmath.org/2612.12518) |
| Family resemblance that genes can't produce | [Challenge](Challenge/Heredity.lean) | the same file as the proof | [Heredity.lean](Heredity.lean) | [Paper](https://hexagonmath.org/2612.12519) |
| Keeping every species in a neutral community | [Challenge](Challenge/SpeciesRescue.lean) | the same file as the proof | [SpeciesRescue.lean](SpeciesRescue.lean) | [Paper](https://hexagonmath.org/2612.12520) |
| When wrong starting odds show in a person's choices | [Challenge](Challenge/HiddenMistakes.lean) | the same file as the proof | [HiddenMistakes.lean](HiddenMistakes.lean) | [Paper](https://hexagonmath.org/2612.12521) |
| What the tree of survivors determines | [Challenge](Challenge/LostLineages.lean) | the same file as the proof | [LostLineages.lean](LostLineages.lean) | [Paper](https://hexagonmath.org/2612.12619) |
| How many lost lineages the survivors can hide | [Challenge](Challenge/LostTotals.lean) | the same file as the proof | [LostTotals.lean](LostTotals.lean) | [Paper](https://hexagonmath.org/2612.12619) |
| When a small pilot can tell how large a study must be | [Challenge](Challenge/PilotStudies.lean) | the same file as the proof | [PilotStudies.lean](PilotStudies.lean) | [Paper](https://hexagonmath.org/2612.12669) |
| Scheduling by comparisons: twice the number of jobs | [Challenge](Challenge/OnlineComparisons.lean) | the same file as the proof | [OnlineComparisons.lean](OnlineComparisons.lean) | [Paper](https://hexagonmath.org/2612.12700) |
| Scheduling by comparisons: as close to the best as you like | [Challenge](Challenge/NearOptimalComparisons.lean) | the same file as the proof | [NearOptimalComparisons.lean](NearOptimalComparisons.lean) | [Paper](https://hexagonmath.org/2612.12700) |
| Using every human score twice | [Challenge](Challenge/ReuseScores.lean) | the same file as the proof | [ReuseScores.lean](ReuseScores.lean) | [Paper](https://hexagonmath.org/2612.12700) |
| Queues behind a slow station that keeps moving | [Challenge](Challenge/MovingBottleneck.lean) | the same file as the proof | [MovingBottleneck.lean](MovingBottleneck.lean) | [Paper](https://hexagonmath.org/2612.12700) |
| Random walks on networks with very long links | [Challenge](Challenge/LongLinks.lean) | the same file as the proof | [LongLinks.lean](LongLinks.lean) | [Paper](https://hexagonmath.org/2612.12700) |
| The best path through a random grid and its closest rivals | [Challenge](Challenge/LatticePaths.lean) | the same file as the proof | [LatticePaths.lean](LatticePaths.lean) | [Paper](https://hexagonmath.org/2701.00903) |
| How much must stay hidden so that the rivals of the best path stay unpredictable | [Challenge](Challenge/LatticeHidden.lean) | the same file as the proof | [LatticeHidden.lean](LatticeHidden.lean) | [Paper](https://hexagonmath.org/2701.00903) |
| The chance that a path drawn by its reward is the best one | [Challenge](Challenge/LatticeSampling.lean) | the same file as the proof | [LatticeSampling.lean](LatticeSampling.lean) | [Paper](https://hexagonmath.org/2701.00903) |
| When readings can't put a ceiling on future warming | [Challenge](Challenge/WarmingCeiling.lean) | the same file as the proof | [WarmingCeiling.lean](WarmingCeiling.lean) | [Paper](https://hexagonmath.org/2612.13457) |
| Many accurate traces, no single written record | [Challenge](Challenge/ManyTraces.lean) | the same file as the proof | [ManyTraces.lean](ManyTraces.lean) | [Paper](https://hexagonmath.org/2612.13449) |
| Many accurate traces: the exact limit for written records | [Challenge](Challenge/TracesSupremum.lean) | the same file as the proof | [TracesSupremum.lean](TracesSupremum.lean) | [Paper](https://hexagonmath.org/2612.13449) |
| The same local statistics, different entropy per site | [Challenge](Challenge/HiddenDisorder.lean) | the same file as the proof | [HiddenDisorder.lean](HiddenDisorder.lean) | [Paper](https://hexagonmath.org/2612.13452) |
| The same local statistics: the input from sequences of graphs | [Challenge](Challenge/DisorderInput.lean) | the same file as the proof | [DisorderInput.lean](DisorderInput.lean) | [Paper](https://hexagonmath.org/2612.13452) |
| What ancestry at linked positions reveals about a neighboring community | [Challenge](Challenge/LinkedAncestry.lean) | the same file as the proof | [LinkedAncestry.lean](LinkedAncestry.lean) | [Paper](https://hexagonmath.org/2612.13458) |
| Linked ancestry: what one position leaves open, and rates that change in steps | [Challenge](Challenge/AncestrySteps.lean) | the same file as the proof | [AncestrySteps.lean](AncestrySteps.lean) | [Paper](https://hexagonmath.org/2612.13458) |
| Magnetic heat that stays as resistance vanishes | [Challenge](Challenge/MagneticHeat.lean) | the same file as the proof | [MagneticHeat.lean](MagneticHeat.lean) | [Paper](https://hexagonmath.org/2612.13455) |
| How independence in small groups protects wave energies | [Challenge](Challenge/WaveGroups.lean) | the same file as the proof | [WaveGroups.lean](WaveGroups.lean) | [Paper](https://hexagonmath.org/2612.13454) |
| Wave energies: the full equation and the initial rate | [Challenge](Challenge/WavesFull.lean) | the same file as the proof | [WavesFull.lean](WavesFull.lean) | [Paper](https://hexagonmath.org/2612.13454) |
| When relaxation modes force lasting heat | [Challenge](Challenge/LastingHeat.lean) | the same file as the proof | [LastingHeat.lean](LastingHeat.lean) | |
| How many family lines reveal the total size of several communities | [Challenge](Challenge/FamilyLines.lean) | the same file as the proof | [FamilyLines.lean](FamilyLines.lean) | [Paper](https://hexagonmath.org/2612.13456) |
| Family lines: how many are needed at least | [Challenge](Challenge/LinesLower.lean) | the same file as the proof | [LinesLower.lean](LinesLower.lean) | [Paper](https://hexagonmath.org/2612.13456) |
| When a few family lines are not enough | [Challenge](Challenge/FewLines.lean) | the same file as the proof | [FewLines.lean](FewLines.lean) | [Paper](https://hexagonmath.org/2612.13456) |
| Gravity ripples that change how large things look but not where light goes | [Challenge](Challenge/GravityRipples.lean) | the same file as the proof | [GravityRipples.lean](GravityRipples.lean) | [Paper](https://hexagonmath.org/2612.13450) |
| Gravity ripples: how much of the sky is affected | [Challenge](Challenge/RipplesShare.lean) | the same file as the proof | [RipplesShare.lean](RipplesShare.lean) | [Paper](https://hexagonmath.org/2612.13450) |
| When an atom of another mass shows that forces act only between pairs | [Challenge](Challenge/OddAtom.lean) | the same file as the proof | [OddAtom.lean](OddAtom.lean) | [Paper](https://hexagonmath.org/2612.13453) |
| What records and censuses reveal about lost family lines | [Challenge](Challenge/LostRecords.lean) | the same file as the proof | [LostRecords.lean](LostRecords.lean) | [Paper](https://hexagonmath.org/2612.13533) |
| How far clumped matter can shift the average expansion when gravity is weak | [Challenge](Challenge/WeakFieldExpansion.lean) | the same file as the proof | [WeakFieldExpansion.lean](WeakFieldExpansion.lean) | [Paper](https://hexagonmath.org/2612.13534) |
| How much of that shift is left without the uniform part | [Challenge](Challenge/WeakFieldMeans.lean) | the same file as the proof | [WeakFieldMeans.lean](WeakFieldMeans.lean) | [Paper](https://hexagonmath.org/2612.13534) |
| Telling background earthquakes from aftershocks by the times alone | [Challenge](Challenge/QuakeMoments.lean) | the same file as the proof | [QuakeMoments.lean](QuakeMoments.lean) | [Paper](https://hexagonmath.org/2612.13547) |
| The same for regular triggering curves, with far weaker conditions | [Challenge](Challenge/QuakeCurves.lean) | the same file as the proof | [QuakeCurves.lean](QuakeCurves.lean) | [Paper](https://hexagonmath.org/2612.13547) |
| The same with a background that never goes quiet | [Challenge](Challenge/QuakeTiming.lean) | the same file as the proof | [QuakeTiming.lean](QuakeTiming.lean) | [Paper](https://hexagonmath.org/2612.13547) |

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

## How much a share in a resistor network can change

Take a finite connected network of resistors, two terminals $A$ and $B$, and some more terminals. Let $p$ be
the geometric mean of two probabilities for the random walk on the network: that the walk from $A$ meets $B$
before any other terminal, and the same from $B$ to $A$. Put $d = \operatorname{arcosh}(1/p)$.
[NetworkShare.lean](NetworkShare.lean) proves:

- `share_comparison`: if every conductance changes by at most a factor $K$, then $d$ changes by at most a factor $K$,
  for every network.
- `share_comparison_short_routes`: if no route from $A$ to $B$ has more than $N$ links, the same holds for $\sinh(d/(2N))$.
- `exact_realization` and `approximate_realization`: for any finite family of networks nothing better is true.
- `lower_bound_is_sharp` and `half_stays_above_one_seventh`: the bound can't be improved, and for $K = 2$ a share of
  $1/2$ stays above $1/7$.
- `potential_exists_unique` and `share_basics`: the definitions make sense.

The bounds are for $0 < p < 1$ and for networks with the same links. Build it with `lake build NetworkShare`.

## Family resemblance that genes can't produce

[Heredity.lean](Heredity.lean) is about finite Mendelian models of a yes/no trait: any number of genes and versions,
any linkage, any interaction between genes, and chance in development, with random mating, genes that are independent in
the population, and no shared environment or selection.

- `genes_cannot_copy_traits`: suppose each child has the trait with a chance that depends only on which of its parents
  have it, independently for two siblings, and that this chance isn't constant. Then the probabilities for two parents and
  two children stay a fixed distance away from those of every Mendelian model, however many genes it has.
- `parent_child_can_beat_siblings`: in some model parent and child both have the trait more often than two siblings do.
- `siblings_at_least_parent_child`: this can't happen if it doesn't matter which versions lie on the same strand.

Build it with `lake build Heredity`.

## Keeping every species in a neutral community

[SpeciesRescue.lean](SpeciesRescue.lean) is about a closed community of $N$ individuals and $S$ species in which a random
individual dies in each step and a random parent fills the place (the neutral Moran model). A rule may give the place to
another species. Its cost is the long-run average of the total variation distance to the fair lottery, given the past and
the victim. A rule is safe if no species is ever lost.

- `finite_lower` and `long_lower`: a lower bound for the cost of every safe rule, for all $N$ and $S$.
- `guard_exact` and `one_in_thousand`: the exact cost of the rule that acts only when a species would lose its last
  individual, and that this cost is below $1/1000$ if $N \ge 145\,S$.
- `comparison` and `uniform_limit`: the least cost is asymptotic to $(S-1)/(N\log(N/S))$ as $N/S \to \infty$, uniformly in $S$.
- `sample_protection`, `fixed_sample` and `unrestricted_sample`: the same question for rules without memory that see only
  $k$ random survivors.

Build it with `lake build SpeciesRescue`.

## When wrong starting odds show in a person's choices

[HiddenMistakes.lean](HiddenMistakes.lean) is about a person who starts from wrong probabilities for finitely many states
and otherwise reasons correctly. An observer knows the payoffs and the true probabilities, can give the person clues, and
sees a record of the choice. Two states are linked if two neighboring best plans with different records pay differently in
both.

- `hidden_iff`: no clue exposes the mistake if and only if the ratio of believed to true probability is constant on each
  group of linked states.
- `three_suffice`: otherwise a clue with three messages exposes it.
- `uniform_detection`: if the person can buy a test at the same price in every state, then, except for finitely many
  prices, one clue exposes all mistakes of at least a given size by how often the test is bought.
- `rescale_payoffs`: if the payoffs are unknown and may depend on the state, choices alone can't show the mistake. This
  was known.
- `power_obstruction` and `power_representation`: similar statements for people who over- or under-react to evidence.

Build it with `lake build HiddenMistakes`.

## What the tree of survivors determines

[LostLineages.lean](LostLineages.lean) is about lineages that split, die and switch between finitely many states, at rates
that depend on the state and on the time before the present. We see only the family tree of the living descendants of one
founder, with their present states.

- `same_law_iff`: two such models give the same law of this tree if and only if the founder has the same chance of living
  descendants and the rates seen on the tree agree at every age.
- `all_histories` and `history_unique`: all models with the same law, given by the odds that a lineage is lost.
- `any_composition`: at one past age these odds can be in any given positive proportions, if they are small enough and the
  founder can fail to have living descendants.
- `cycle_products` and `equal_splitting`: two things that don't change between such models.
- `reversal_example`: two models with the same law and opposite directions of change.
- `hazard_threshold` and `hazard_sharp`: how much extra death is needed to hide the direction, with the best constant.
- `extinction_exists` and `likelihood_exists`: the equations that define the law have exactly one solution.

The law of the tree is defined by these equations. No random process is constructed in Lean.

Build it with `lake build LostLineages`.

## How many lost lineages the survivors can hide

[LostTotals.lean](LostTotals.lean) continues [LostLineages.lean](LostLineages.lean) and uses its definitions. If the law of
the survivors' tree is known, which odds of being lost are possible at past ages?

- `several_ages` and `one_age`: the exact test, for finitely many past ages together and for one.
- `any_proportions`: at finitely many ages together, the odds can be in any given positive proportions, if they are small
  enough and the founder can fail to have living descendants.
- `cutoff_spec` and `any_number`: for every past age there is a finite cutoff. All positive odds are possible at that age if and
  only if the founder's own odds reach the cutoff.
- `sharp_cap`: if they don't, then every sum of the odds with positive weights has a sharp upper bound. It is attained only if
  there is a single state. With the expected numbers of surviving lineages as weights, the sum is the expected number of lost
  lineages.
- `equal_splitting_rule`: the condition in closed form if the splitting rates seen on the tree don't depend on the state.
- `unknown_survival`: if the founder's chance of having living descendants isn't known, then all positive odds are possible.
- `carry_spec`: the equation behind the test has exactly one solution.

Build it with `lake build LostTotals`.

## When a small pilot can tell how large a study must be

[PilotStudies.lean](PilotStudies.lean) is about a study that measures $d$ effects at once, with one noisy reading of each
effect in every round, and that is finished when all signs are right with probability 90%. The effects have sizes between
$r$ and $Br$, and within one truth the largest is at most $H$ times the smallest. A pilot forecasts within a factor $C > 1$
if its number is, with probability at least 90%, at least the needed size and at most $C$ times that size.

- `dividing_line`: for $1 \le H \le B$, a pilot that costs a vanishing share of the study can do this if and only if
  $H^2 \le C$.
- `signs_needed_size`: the study needs about $\log d / r^2$ rounds.
- `below_line`, `below_line_sharp`, `above_line`, `above_line_enough`, `on_line` and `on_line_sharp`: the order of the
  pilot's size for $H^2 < C$, $H^2 > C$ and $H^2 = C$.
- `forecast_dearer`: for another task, estimating all effects by thresholding, there are two scenarios such that 16 rounds
  are enough for the study in the first one, while a pilot that forecasts reliably in both needs about $\sqrt d$ rounds.
- `signs_needed_exists` and `threshold_needed_exists`: the needed sizes exist.

Build it with `lake build PilotStudies`.

## Scheduling jobs of unknown length by comparisons

Jobs arrive over time on one machine. The scheduler doesn't know their lengths, may interrupt them, and may ask which of
two present jobs has less work left. The total flow time is the sum over the jobs of the time from arrival to completion.

- `NearOptimalComparisons.near_optimal` in [NearOptimalComparisons.lean](NearOptimalComparisons.lean): there is a constant
  $C$ such that for every $0 < \varepsilon \le 1$ one scheduler, which isn't told the number of jobs, asks at most
  $Cn/\varepsilon^2$ questions for $n$ jobs, and at every moment has at most $1+\varepsilon$ times as many unfinished jobs as
  any schedule made with full knowledge. So its total flow time is at most $1+\varepsilon$ times the best.
- `OnlineComparisons.linear_comparisons_suffice` in [OnlineComparisons.lean](OnlineComparisons.lean): a simpler scheduler,
  which is told $n$, asks at most $2n$ questions, and its total flow time is at most 19 times the best.
- `play_is_schedule` in both files: what the scheduler does is a schedule in the usual sense.

Build them with `lake build NearOptimalComparisons OnlineComparisons`.

## Using every human score twice

In [ReuseScores.lean](ReuseScores.lean) a small sample has a trusted score and the scores of several automatic judges, and a
large cheap sample has only the judges' scores. The trusted scores train a rule that combines the judges, one from a finite
list, and also correct its bias.

- `coverage`: an interval for the mean trusted score that holds with probability at least $1-\alpha$ although every trusted
  score is used for both, for every finite sample size, law, list of rules and learner. `deletion_bound`,
  `coverage_two_laws`, `estimate_inside` and `best_learner_exists` belong to it.
- `reuse_short`, `split_long` and `reuse_beats_splitting`: on certain panels of nearly identical judges the expected length
  of this interval is of order at most $1/n$ if the learner picks a rule with the least total error and there are at least
  $n^2$ cheap observations. Every honest split of the $n$ trusted scores into a training part and a correction part has
  expected length of order at least $1/\sqrt n$, on average over the hidden rules. For every fixed rule $f$, an honest split
  must cover $E_P[Y-f(Z)]+E_H[f(U)]$ at the stated confidence level for every pair of laws $P$, $H$ for which this sum lies
  in $[0,1]$ (`HonestSplit` in the file).

The first group follows from known ideas in a few lines. Build it with `lake build ReuseScores`.

## Queues behind a slow station that keeps moving

In [MovingBottleneck.lean](MovingBottleneck.lean), $\lfloor\rho n\rfloor$ particles sit in $n \ge 2$ queues. Every queue serves
at rate 1 and sends the served particle to a uniformly chosen other queue, except one slow queue with rate $r < 1$. At rate
$\mu_n$ a uniformly chosen queue becomes the slow one. Queue lengths are divided by $n$. For the limit, $\rho > r/(1-r)$ and
$n\mu_n \to \lambda > 0$.

- `finite_stationary_exists_unique`: the finite system has exactly one stationary law.
- `epoch_regular`: between two moves of the slow queue the limit follows an explicit deterministic flow.
- `equilibrium_exists_unique`: exactly one law is unchanged by a move of the slow queue followed by this flow for an
  exponential time of rate $\lambda$.
- `stationary_limit`: the scaled stationary laws converge to it, with convergence in the coordinatewise topology.
- `persistent_condensates`: under this law the number of queues of positive scaled length is finite and at least one, and
  every number $k \ge 1$ has positive probability. So several huge queues exist at the same time with positive probability.

Build it with `lake build MovingBottleneck`.

## Random walks on networks with very long links

[LongLinks.lean](LongLinks.lean) is about long-range percolation on $\mathbb Z^d$ at the critical point: two points are linked
independently with a probability that depends on their difference. An infinite critical cluster is obtained as a limit of
size-biased clusters from below the critical point.

- `susceptibility_limits`: such limits exist, and in every one of them the origin's cluster is infinite with finite degrees.
- `volume_and_resistance`: if the critical cluster size $S$ satisfies $P(S \ge n) \le C/\sqrt n$, then in every limit the ball
  of radius $r$ around the origin has volume (the sum of the degrees) between $r^2/L$ and $Lr^2$ except with probability of
  order $1/L$, and the resistance from the origin to the outside of the ball is at least $r/L$ except with probability of
  order $1/\sqrt L$.
- `alexander_orbach`: under the same condition the return probability of the random walk at time $t$ is $t^{-2/3}$ up to powers of
  $\log t$, almost surely. So the spectral dimension is 4/3.
- `exact_long_range`: for the interaction $|x|^{-d-\alpha}$ with $\alpha > 0$ and $d > 3\alpha$ the condition holds, so the
  spectral dimension is 4/3.

Closely related work by T. Hutchcroft and L. Reeves, on the intrinsic geometry of critical long-range percolation clusters,
was announced as in preparation before this proof was found. Build it with `lake build LongLinks`.

[A separate workflow](.github/workflows/new-questions.yml) builds the last twelve proofs and runs the comparator on
[network_share.json](comparator/network_share.json), [heredity.json](comparator/heredity.json),
[species_rescue.json](comparator/species_rescue.json), [hidden_mistakes.json](comparator/hidden_mistakes.json),
[lost_lineages.json](comparator/lost_lineages.json), [lost_totals.json](comparator/lost_totals.json),
[pilot_studies.json](comparator/pilot_studies.json),
[online_comparisons.json](comparator/online_comparisons.json),
[near_optimal_comparisons.json](comparator/near_optimal_comparisons.json),
[reuse_scores.json](comparator/reuse_scores.json), [moving_bottleneck.json](comparator/moving_bottleneck.json) and
[long_links.json](comparator/long_links.json). All of them use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

AI systems, OpenAI GPT-6.3 Astra and Claude Opus 5.6, found these proofs, together with Claude Fable 5.2 for queues and long
links. GPT-6.3 Astra and Claude Opus 5.6 also posed the questions, except the ones about
scheduling, human scores, queues and long links. These start from questions
[tcs-2](https://after42.org/questions.html#q=tcs-2), [statistics-3](https://after42.org/questions.html#q=statistics-3),
[math-26](https://after42.org/questions.html#q=math-26) and [math-11](https://after42.org/questions.html#q=math-11) of the AI system After42 (CC BY 4.0), see F. Nie et al.,
[Can AI Propose Interesting Research Questions?](https://after42.org/research/can-ai-propose-interesting-research-questions/),
October 2026. GPT-6.3 Astra wrote the first two Lean proofs, and Claude Opus 5.6 wrote the
others.

## The best path through a random grid and its closest rivals

[LatticePaths.lean](LatticePaths.lean) is about a square grid with an independent random reward at every point, exponential with mean
one. A path goes from one corner to the opposite one with steps to the right and up, and collects the rewards on its way. How far
behind the best path are its closest rivals? This is question
[math-19](https://after42.org/questions.html#q=math-19) of the AI system After42 (CC BY 4.0), and the answer is yes, as its notes predict.

- `spectrum`: multiply all the gaps by the size `n` of the grid. As `n` grows, they look like the sums of all finite subsets of a
  Poisson process with rate 1/2. Each rival is the best path with a few independent small detours, and the costs of the detours add up.
- `spectrum_borel`: the probabilities converge for every Borel set of values, not only for the sets that convergence in law covers.
- `gaps_law`: the input for it. There are arbitrarily small `t` such that, on large grids, the best alternative at a step of the best
  path costs at most `t` for about a fraction `t/4` of the steps. The average error of this share, divided by `t`, is as small as you like.
- `spectrum_of_gaps`: `gaps_law` implies `spectrum`.

The limit is stated with the joint laws of the sums of finitely many continuous test functions with compact support. By a standard
theorem (Kallenberg) this is convergence in distribution of the random measures. J. B. Martin, A. Sly and L. Zhang describe the
surroundings of the best path in [Convergence of the environment seen from geodesics in exponential last-passage
percolation](https://arxiv.org/abs/2106.05242); the first proof used their theorem, and the proof here replaces it by a direct argument.

GPT-6.3 Astra found the proof and wrote the statement and the Lean proof. GPT-6.2 Sol criticized the statement. Both of them and Claude
Fable 5.2 checked parts of the argument before, and Claude Opus 5.6 joined the two halves and added the short proof of `spectrum_borel`. The proof is in [Spectrum.lean](LatticePaths/Spectrum.lean), [Bridges.lean](LatticePaths/Bridges.lean) and
[Gaps.lean](LatticePaths/Gaps.lean). [A separate workflow](.github/workflows/lattice-paths.yml) builds it and runs the comparator on
[lattice_paths.json](comparator/lattice_paths.json). Build it with `lake build LatticePaths`.

[LatticeHidden.lean](LatticeHidden.lean) goes on from there. Someone who sees the whole grid hides at most k(n) rewards and publishes everything else, the best path, its score and the hidden places
included. The places can be chosen so that the law of the rivals' losses, given all that, still tends to the same limit, if and only if
k(n) tends to infinity, however slowly. With at most k hidden rewards the distance is at least the chance that a Poisson number of mean K/2 is larger than k.
The result was found by GPT-6.3 Astra in the ChatGPT app. GPT-6.3 Astra also wrote the statement and the Lean proof, and GPT-6.2 Sol
criticized the statement. The comparator checks it with [lattice_hidden.json](comparator/lattice_hidden.json). Build it with `lake build LatticeHidden`.

[LatticeSampling.lean](LatticeSampling.lean) goes on from there. If a path is drawn with probability proportional to exp(c·n·reward), the chance that it is the best path, averaged over the grids, tends to
2^(−1/(2c)), which is 1/√2 for c = 1. The mean of the logarithm of the relative partition function tends to π²/(24c), all its transforms
converge, and the total weight of all far paths is bounded uniformly in the size of the grid. After42 had proposed the limit for c = 1.
The result was found by GPT-6.3 Astra in the ChatGPT app. GPT-6.3 Astra also wrote the statement and the Lean proof, and GPT-6.2 Sol
criticized the statement. The comparator checks it with [lattice_sampling.json](comparator/lattice_sampling.json). Build it with `lake build LatticeSampling`.

## When readings can't put a ceiling on future warming

[WarmingCeiling.lean](WarmingCeiling.lean) is about linear models of a warming planet: finitely many places store heat, exchange
it both ways and lose it to space. Only their total heat capacity is limited, by `C`, and no place may end up more than `A` times
as warm as the average. The data are intervals for the average warming and upper limits for the stored heat at a few times.

- `finite_threshold`: the exact test. If the warming intervals contain a point in the interior of the cone of possible responses
  (exact readings are allowed), then the eventual warming has no ceiling if and only if `A` is at least 1, at least every ratio of heating to storage limit, and at
  least `1/√(Cβ)`, where the readings determine `β`. The heating may grow like a power of time.
- `single_threshold` and `single_sharp`: the test for one reading of each kind, and the best ceiling when there is one.
- `small_witnesses`: if there is no ceiling, then models with at most `2J+2` places already show it, for `J` warming readings.
- `polynomial_threshold`: the test in terms of polynomials for constant heating and readings at equally spaced times.
- `two_exact_readings`: a worked example with two exact readings.
- `energy_balance` and `every_network`: the formulas are the physics they stand for, and nothing is lost in the form used here.

Build it with `lake build WarmingCeiling`.

## Many accurate traces, no single written record

[ManyTraces.lean](ManyTraces.lean) is about a quantum system that leaves several separate traces of itself.

- `many_traces`: for any number of traces, any number of possible answers and any error there is a finite list of questions such
  that every single trace answers every question of the list almost perfectly, while a written record that is made before the
  question is chosen does little better than guessing on average, and also for some question and preparation whose answer is certain.
- `guessing`: uniform guessing always reaches the matching bound, so no larger failure is possible for all records.
- `shift_phase_moment`: the inequality about shifts and signs that drives the proof.

Build it with `lake build ManyTraces`.

[TracesSupremum.lean](TracesSupremum.lean) goes on from there. `traces_supremum`: over all such examples, the best possible
guarantee for a written record has error 1 - 1/a for questions with a answers, and no single example reaches that number.
GPT-6.3 Astra wrote the statement and the Lean proof, and GPT-6.2 Sol criticized the statement. Build it with `lake build TracesSupremum`.

## The same local statistics, different entropy per site

[HiddenDisorder.lean](HiddenDisorder.lean) is about two sequences of growing finite spin systems with the same finite-range rule.

- `hidden_entropy`: take two sequences of finite networks with the same local patterns and a parity rule whose numbers of
  solutions differ by a fixed amount per site on a logarithmic scale. Then there are systems at a fixed positive temperature with the
  same local statistics of patterns and spins, exponentially decaying covariances, and entropies per site that differ in the limit.
- `thermal_of_local`: the same conclusion for a rule that satisfies two local conditions.

That such networks exist is a hypothesis here. It follows from recent preprints, which have not been refereed.
Build it with `lake build HiddenDisorder`.

[DisorderInput.lean](DisorderInput.lean) goes on from there. `input`: two sequences of graphs of degree at most three with
the same local limit and different limits of the adjacency rank over the field with two elements give a parity rule with the difference
in the number of solutions that `hidden_entropy` starts from. That such graphs exist remains a result of others, not proved here.
GPT-6.3 Astra wrote the statement and the Lean proof, and GPT-6.2 Sol criticized the statement. Build it with `lake build DisorderInput`.

## What ancestry at linked positions reveals about a neighboring community

[LinkedAncestry.lean](LinkedAncestry.lean) is about two chromosomes sampled today in community A. Backward in time their lines can
merge, move between A and a second community, and be separated by crossovers. The data are the exact joint laws of the merger times at two
linked positions, up to a fixed time.

- `smooth_identification`: for smooth positive rates and known spacings that have a finite accumulation point, these laws determine
  all five rates on the whole time interval: mergers in both communities, movement both ways and crossovers.
- `constant_identification`: for constant rates a single known spacing is enough.
- `identification_off_balance`: an easier case with a condition on the first history.
- `models_exist`: the equations that define the laws have solutions for all rates of this kind.

Build it with `lake build LinkedAncestry`.

[AncestrySteps.lean](AncestrySteps.lean) goes on from there. `single_position`: from the ancestry times at
one position alone, every small smooth change of one movement rate can be hidden by the other rates. `steps_identification`: for rates that
are constant on finitely many pieces, one known spacing between the two positions determines the whole history, except at finitely many times.
GPT-6.3 Astra wrote the statement and the Lean proof, and GPT-6.2 Sol criticized the statement. Build it with `lake build AncestrySteps`.

## Magnetic heat that stays as resistance vanishes

[MagneticHeat.lean](MagneticHeat.lean) follows a weak magnetic field in one explicit driven flow that is smooth until time one and
in which every particle has exactly one path.

- `heat_limit`: the total heat tends to 1/84 as the electrical resistance tends to zero through all positive values.
- `ideal_return`: without resistance the field returns exactly to where it started, and there is no heat.
- `forced_euler` and `particle_paths`: the flow solves the driven Euler equations, and its particle paths exist, are unique and
  can be reversed.
- `induction_bounds` and `physical_laws`: the field exists for every resistance, solves the induction equation, and its energy and heat are the
  usual spatial averages.

Build it with `lake build MagneticHeat`.

## How independence in small groups protects wave energies

[WaveGroups.lean](WaveGroups.lean) is about a cubic wave equation in a periodic box, cut off to finitely many modes. The starting
waves are random and only small groups of modes are known to look independent.

- `four_mode_protection`: if every four modes look like independent Gaussian ones, then the average change of the wave energies is small
  for a time that grows as the nonlinearity gets weaker, however the other modes depend on each other.
- `even_mode_protection`: a longer time if larger groups look independent.
- `rectangle_transfer`: groups of three aren't enough. An explicit law on four modes that matches every group of three moves energy at a
  definite rate, and the information needed for it is estimated from both sides.

Build it with `lake build WaveGroups`.

[WavesFull.lean](WavesFull.lean) goes on from there. `full_protection` gives the bounds of `four_mode_protection`
and `even_mode_protection` for the equation without the cutoff, for any regular solutions whose coefficients depend measurably on the
starting phases (their existence is a known theorem and not proved here). `initial_mean_rate`: if groups of four look independent, no mean
intensity starts to change at time zero.
GPT-6.3 Astra wrote the statement and the Lean proof, and GPT-6.2 Sol criticized the statement. Build it with `lake build WavesFull`.

## When relaxation modes force lasting heat

[LastingHeat.lean](LastingHeat.lean) is about finite Markov chains with positive transition probabilities. Only the relaxation modes are
known, that is, the eigenvalues with their multiplicities. How little heat (entropy production per step) can a chain with these modes have?

- `entropy_floor`: if the traces of powers of all chains with these modes stay below a common ratio `r < 1` of those of a reversible
  comparison, then every such chain, however large, costs at least `√(1−r²)·log((1+√(1−r²))/(1−√(1−r²)))`.
- `positive_split_converse` and `bounded_size_split`: when the modes split into those of a reversible chain and a leftover block, the
  cost can be made as small as one likes; at bounded size this is the only way.
- `finite_tests` and `moment_obstructions`: finitely many tests that decide the question at each precision, and three simple inequalities that
  force a cost.
- `odd_example`, `cheap_example` and `nonsplit_example`: three explicit chains, one of each kind.
- `sameModes_iff_charpoly`: equal traces of all powers mean equal modes.

Build it with `lake build LastingHeat`.

## How many family lines reveal the total size of several communities

[FamilyLines.lean](FamilyLines.lean) is about several communities whose sizes and movement rates change freely over time. The family
tree of a few people sampled today in one community is followed back in time. Its exact law is known, but not where the lines were.

- `total_identified`: with `d` communities, the law for `4d-2` lines determines the total effective size of all communities at every
  past time, if a line in the sampled community can always move directly to every other community.
- `reached_identified`: with at most `D` communities and without that condition, the law for `4D-2` lines determines how many communities
  a line can have reached, and their total effective size.
- `histories_exist` and `evolution_well_posed`: the equations that define the law have exactly one solution for all rates of this kind.

[FewLines.lean](FewLines.lean) builds on this file and shows that a few lines are not enough.

- `bounded_count_lower_bound`: `n` lines can fail to tell `n+1` communities from `n+2`, all of the same constant size.
- `known_count_lower_bound`: with `2n+2` communities and identical movement rates, `n` lines can fail to determine the total size.

Build them with `lake build FamilyLines FewLines`.

[LinesLower.lean](LinesLower.lean) goes on from there. `lower_a`: D - 2 lines can't always tell D - 1 communities
from D. `lower_b`: for d communities, half of d lines (rounded down) don't always determine the total size, even if all movement rates are
the same. Both hold for all smaller numbers of lines with the same examples.
GPT-6.3 Astra wrote the statement and the Lean proof, and GPT-6.2 Sol criticized the statement. Build it with `lake build LinesLower`.

## Gravity ripples that change how large things look but not where light goes

[GravityRipples.lean](GravityRipples.lean) is about exact solutions of Einstein's vacuum equations with two symmetries, in which two gravity
waves cross and carry ripples of a small size `h`. They are compared with one smooth spacetime that doesn't depend on `h`.

- `crossing_vacua`: for every small amplitude and every `h` such a solution exists, and its metric differs from the smooth one by at
  most a constant times `h`, in fixed coordinates on a bounded region.
- `crossing_distance_stripes`: at a fixed amplitude, the light rays that reach an observer from two patches of the sky also differ by at most a
  constant times `h`. But the angular diameter distances don't converge: on alternating stripes of the sky they stay smaller or
  larger than the smooth ones by a fixed amount, however small `h` is.

The smooth spacetime isn't a vacuum: it contains light-like matter. That ripples can add up to such matter was known.
Build it with `lake build GravityRipples`.

[RipplesShare.lean](RipplesShare.lean) goes on from there. `stripe_fraction_tendsto` gives the limiting share of the sky
for each of the two kinds of stripes. By `almost_whole_sky` the stripes can cover more than any given fraction below 1 of the sky, and by
`distance_not_tendstoInMeasure` the distances don't converge in measure. `patches_solidAngle` is the size of the two patches of sky.
GPT-6.3 Astra wrote the statement and the Lean proof, and GPT-6.2 Sol criticized the statement. Build it with `lake build RipplesShare`.

## When an atom of another mass shows that forces act only between pairs

[OddAtom.lean](OddAtom.lean) is about a fixed number of identical atoms in a periodic box in thermal equilibrium. Their energy can be
any smooth function that treats all atoms alike, so whole groups of atoms may interact. The question is whether measurements can show
that only pairs do.

- `one_odd_atom`: the static scattering, the fourth time derivative at zero of coherent minus self scattering, and the sixth time
  derivatives at zero of the mean squared displacement of an ordinary atom and of one atom with a different mass agree with those of
  a smooth pair energy exactly if the energy is this pair energy plus a constant.
- `reconstruct_error`: for any smooth trial pair energy, the same four readings determine the mean squared error of its force
  derivatives.
- `global_motion` and `smooth_data`: Newton's equations have exactly one solution for all times, and all the readings exist.
- `three_atom_example`: some smooth energy of three atoms isn't a pair energy.

The readings are exact and the temperature and the masses are known. Nothing is claimed here about an infinite liquid.
Build it with `lake build OddAtom`.

## What records and censuses reveal about lost family lines

[LostRecords.lean](LostRecords.lean), with most of the proof in [LostRecords/Foundations.lean](LostRecords/Foundations.lean), is about family lines that split, die or switch among finitely many states at rates that can
change over time. The founder's state and age are known. The observed tree shows the dates of splits and the states of the sampled
tips. A lost line has no sampled descendant today. GPT-6.3 Astra posed the questions and found the results.

Each present descendant is sampled independently with a positive probability that can depend on its state. Both visible and lost
lines can leave records at the same continuous rate for a given age and state. Leaving a record doesn't harm the line.

- `sample_empty_exists` and `sample_like_exists`: the probability of sampling nobody and the density of each dated ordered tree
  rooted below the founder exist uniquely, the probability lies in `[0,1)` and the density is nonnegative and positive above the root.
- `singleton_bound`: at every age and in every starting state, the probabilities of sampling just one tip, summed over its possible
  states, add up to at most the probability of sampling somebody.
- `count_empty_exists` and `count_like_exists`: if each lost line at any age from today up to but excluding the founder's age
  contributes a nonnegative integer by state and older lines leave records at nonnegative rates, the joint probabilities and tree
  densities for each count exist uniquely, are nonnegative and sum to the ordinary ones, with positive density for zero records
  above both the root and the chosen age.
- `four_tips`: if recording rates are positive throughout, the tree densities and the densities for trees with at most one record
  for one through four tips determine all sampling and empty probabilities and all recording, splitting, death and switching rates,
  even up to a common unknown positive multiplier, which must be one.
- `finite_bit`: under the same conditions, knowing whether the record count belongs to any given finite set with maximum `K > 0`
  gives the same result using trees with up to `2K+2` tips.
- `first_threshold`: for any finite set of states and founder, a whole interval of completely sampled models of age one have
  survival probability one half in every state, unit switching rates and identical tree and zero-record densities at every size,
  while midpoint splitting and present death rates increase strictly and midpoint recording rates decrease strictly.

The remaining results assume complete sampling. Loss odds are the probability of extinction divided by the probability of survival.
Censuses take place between today and the founder's age. For counts on a given nonempty tree, they avoid its split dates.
Compatible histories give the same survival probability and the same tree law given survival.

- `census_gradient`: at any census age, the probabilities given survival of one tip in each possible state and just one line at
  the census form the product of the positive gradient of the founder odds carried from that age and the younger singleton matrix
  given survival, with the tangent strictly above the carried odds at every other nonnegative starting vector by at most a constant
  times the squared distance.
- `census_at_age`: the tree law given survival and those joint probabilities from one error-free census determine the loss odds
  in every state at that age without knowing the founder's survival probability.
- `census_full_support`: if each family's observed census age is drawn independently of its whole history from a common law giving
  positive probability to every interior open interval, the same data at almost every age determine the loss odds, extinction
  probabilities and all demographic rates throughout the closed interval.
- `tight_counts`: if the founder's loss odds are below the cutoff for a census age, then for any fixed tree one upper bound makes
  the chance of exceeding it as small as desired in every state and every compatible history.
- `large_counts` and `joint_large_counts`: if the founder's odds reach the cutoff for the oldest of finitely many censuses, then
  for any fixed tree and any targets by age and state, one compatible history makes the sum of the chances of missing the targets
  arbitrarily small, so all counts strictly exceed their targets with probability arbitrarily close to one both under its joint
  law and under any coupling with those same chances of failure.
- `weighted_empty_exists` and `weighted_like_exists`: for any finite schedule and weights in `[0,1]` by age and state, the
  weighted extinction probabilities and tree densities exist uniquely, lie between zero and their ordinary values and, for the
  densities, are positive above the root.
- `census_paths`: for these weights, carrying the differences between ordinary and weighted extinction probabilities divided by
  survival between censuses and updating them at each census gives a unique solution, and the unique equations for the next
  switch on each surviving branch recover the joint generating function given the tree, while for positive extinction probability
  the generating function given extinction is one minus the final carried founder value divided by the founder's loss odds.
- `joint_mass_exists` and `joint_marginals`: for each tree and finite schedule, even an empty one, the generating function
  determines exactly one joint probability distribution of lost counts by age and state, and each marginal agrees with the
  corresponding single-census count equations.
- `joint_family_classification`: compatible histories give the same joint count laws on every admissible tree exactly when their
  odds agree at every census, and a sequence of odds starting at zero gives exactly one such family of laws from a single history
  exactly when each successive vector equals the preceding one carried to that age or exceeds it in every state, and the final
  odds carried to the founder don't exceed the prescribed founder odds.
- `one_age_mixture`: for a fixed tree and one census, all histories with the same tree law given survival, even with different
  survival probabilities, share a distribution of strictly positive finite intensities under which the counts are conditionally
  independent Poisson variables with means equal to the intensities times the respective loss odds.
- `census_path_measure`: for a fixed tree with measurable individual states, the nonnegative density of state paths on surviving
  branches integrates to the positive tree density given survival, and averaging an exponential of the time spent in each state
  under the normalized path measure gives the joint generating function for every finite schedule and choice of weights.
- `extinct_mass_exists`: if the founder's family has positive probability of extinction, the weighted extinction probability
  divided by that probability determines exactly one joint count distribution given extinction for any finite schedule, even an
  empty one.

The statements use exact likelihood equations and don't construct a probability law on complete family histories or all dated trees,
give a count process for a continuum of ages or say how few tips suffice.
Build it with `lake build LostRecords`.

## How far clumped matter can shift the average expansion when gravity is weak

[WeakFieldExpansion.lean](WeakFieldExpansion.lean) compares a universe with clumped matter to a smooth, spatially flat one with scale
factor `a` on a fixed closed time interval. Space is a torus. Time isn't shifted between points, and gravity enters through two
potentials, one in the lapse and one in the spatial metric. Both are at most `h` in absolute value. Matter satisfies the dominant energy
condition, and any cosmological constant is allowed. The constants below depend only on `a`, the time interval and the cosmological constant.

- `mean_square`: for small `h`, on every slice, the integral over proper volume of the squared difference between one third of the local
  expansion rate and `a'/a` is at most a constant times `h`. Nothing is assumed about the density, the total energy or the derivatives
  of the potentials.
- `averaged_rates`: the volume average of the local rate and one third of the logarithmic derivative of the volume both differ from
  `a'/a` by at most a constant times the square root of `h`, and from each other by at most a constant times `h`. The square of the average
  rate is within a constant times `h` of the value that the average density gives.
- `sharpness`: with `a = t^(2/3)` on `[1,2]` and no cosmological constant, for every `h` up to `1/4` there is an example in which both errors equal
  the square root of `h` divided by 100.
- `concentrated_sharpness`: the same size of error occurs with total energy at most 1.34 and a density peak at least `m²` times the
  average density, for `h = 1/m²` and every whole number `m` from 100 on.
- `dust_linear`: if the matter is dust with one smooth velocity at each point and the smooth universe has no pressure, both errors are
  at most a constant times `h`.

In both examples the shift comes from an oscillation that is the same everywhere, so they don't show that clumping causes it. The
statements hold in this one choice of coordinates and say nothing about light from distant objects.
The question comes from Shao-Jiang Wang's list
[100 open problems in theoretical physics](https://wangshaojiang.wordpress.com/2026/09/02/100-open-problems-in-theoretical-physics/) (number 25).
GPT-6.3 Astra found the results, starting from an outline by GPT-6.3 Astra and Claude Opus 5.6.
Build it with `lake build WeakFieldExpansion`.

## How much of that shift is left without the uniform part

[WeakFieldMeans.lean](WeakFieldMeans.lean) goes on from `WeakFieldExpansion`, with the same model and definitions. It separates the part of
the shift that comes from the plain averages of the two potentials over space.

- `uniform_part`: up to an error of at most a constant times `h^(3/2)`, the two averaged rates differ from `a'/a` only by terms given by these
  averages: minus the time derivative of the average spatial potential, and for the averaged local rate also minus `a'/a` times the
  average lapse potential. Again nothing is assumed about the density, the energy or the derivatives.
- `zero_mean_rates`: if both averages are zero at every time, both errors are at most a constant times `h^(3/2)`.
- `zero_mean_sharpness`: with `a = t^(2/3)` on `[1,2]`, for `h = 1/m²` and every whole number `m` from 100 on, there is an example with zero averages,
  total energy at most 1.34 and a density peak at least `m²` times the average density in which both errors reach `h^(3/2)` divided by 50,000.
  At another time both errors are zero while the local rates still vary, with a variance of at least `h` divided by 25,000.

The example combines a standing wave with a static term that gives the density peak. It isn't claimed that the
peak causes the shift. The terms given by the averages have precedents in perturbation theory (the paper names the sources).
GPT-6.3 Astra found the results and wrote the Lean proofs. Claude Opus 5.6 checked the results and wrote the formal statement.
Build it with `lake build WeakFieldMeans`.

## Telling background earthquakes from aftershocks by the times alone

[QuakeMoments.lean](QuakeMoments.lean) and [QuakeTiming.lean](QuakeTiming.lean), each with a first part in the folder of the same name, are
about models of events that trigger later events, as earthquakes trigger aftershocks. Background events come at a random rate that may
change over time. Each event triggers further events after random delays, by the same triggering curve, fewer than one on average.
Only the times are seen, not which events were triggered. Do the exact statistics of the times determine the share of triggered events?

The background rate is nonnegative with a finite positive mean. Its statistics don't change over time and look the same forward and
backward in time. It doesn't depend on the triggered events. The triggering curve is bounded, and continuous at positive delays.

- `QuakeMoments.identify`: if two such models give the same law of event times, and the rate of at least one background has a finite 256th
  moment, then the triggering curves agree, their areas agree (the area is the share of triggered events), and so do the laws of the two
  backgrounds.
- `QuakeTiming.identify_of_positive_floor` and `identify_of_persistent`: the same without the moment condition, if one background rate
  always stays above a fixed positive number, or if its activity in a fixed window persists under every exponential reweighting.
- `triggering_iff`: without either condition, the times show whether there is any triggering at all.
- `proportional_of_same_timing`: without the symmetry in time, the two curves are still positive multiples of each other, if neither is zero.
- `family_well_defined`: the equation for the family that starts from one event has exactly one solution.

The law of the times is given by its probability generating functional; the random process itself isn't constructed. The result is about exact
laws, not about a finite earthquake catalog, and it uses no places or magnitudes.
GPT-6.3 Astra asked the question, GPT-6.3 Astra and Claude Opus 5.6 found the results, and GPT-6.3 Astra wrote the Lean proofs. The
closest earlier work we know is by [Petrillo](https://arxiv.org/abs/2612.26908), who shows when a self-triggering process has the same law
as one driven by a hidden rate alone, and by [Kresin, Tang, Baeumer and Wang](https://arxiv.org/abs/2605.13004).
Build them with `lake build QuakeTiming QuakeMoments`.

[QuakeCurves.lean](QuakeCurves.lean) goes on from these two files, with the same model and definitions, and needs much less of the background
if the triggering curve is regular. In the first two, the two conditions may hold in different models.

- `identify_of_log_convex`: if one of the two curves is positive with convex logarithm at positive delays, a finite third moment of
  one background rate is enough for everything that `identify` gives. By `standard_curves` this covers the two usual curves for aftershocks,
  exponential and modified Omori.
- `identify_of_bounded_variation`: if one of the two curves has bounded variation, a finite eleventh moment is enough. By
  `bounded_variation_of_antitone` this covers every curve that never increases.
- `identify_of_starts_from_zero`: if there is triggering but its curve tends to zero at zero delay (`starts_from_zero_of_limit`), nothing
  beyond the finite mean is needed, and the background doesn't have to look the same forward and backward in time.

GPT-6.3 Astra found these results, with the third moment for exponential and Omori curves. Claude Opus 5.6 checked
them, extended the third moment to curves with convex logarithm and wrote the formal statement. GPT-6.3 Astra wrote the Lean proofs.
Build it with `lake build QuakeCurves`.
