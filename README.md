# Metric cotype at the square-root scale

This repository contains Lean proofs for three papers on metric cotype. They determine the infimum of the universal scaling exponents, show that it is never attained and quantify the cost of approaching it.

| Paper | Statements | Verification |
| --- | --- | --- |
| [The square-root exponent in metric cotype](https://hexagonmath.org/2612.02097v1) | [Theorems 1 and 2](Statement.lean) | [Audit](Audit.lean) |
| [Failure of the square-root scale in metric cotype](https://hexagonmath.org/2612.02361v1) | [Pointwise bounds](SharpMetricCotype/Book/Statement.lean) and [consequences](SharpMetricCotype/Book/Consequences.lean) | [Guide](Book-verification.md), [audit](SharpMetricCotype/Book/Audit.lean) and [dependency check](Trace.lean) |
| The price of the square-root exponent in metric cotype | [Price bounds](SharpMetricCotype/Price/Statement.lean) and [single-space obstructions](SharpMetricCotype/Price/Laws.lean) | [Guide](Price-verification.md), [audit](SharpMetricCotype/Price/Audit.lean) and [dependency check](TracePrice.lean) |

## The price of the square-root exponent in metric cotype

At cotype two, put $p=\lceil1/(2\delta)\rceil$. For $C>\sqrt 2$ and $\delta>0$, [`Price.endpoint`](SharpMetricCotype/Price/Statement.lean) proves

$$
\frac{(C/\sqrt 2)^p}{44} \le G_{2,C}(\delta) \le 2e^3 C^p .
$$

[`Price.above_two`](SharpMetricCotype/Price/Statement.lean) bounds the lower and upper logarithmic exponents for $q>2$ and $C>2\sqrt e$. In both cases the side is common to all spaces in the cotype class. The [single-space theorems](SharpMetricCotype/Price/Laws.lean) choose a separable reflexive space before the excess exponent and a counterexample map before the ternary step law. [Fixed side bounds](SharpMetricCotype/Price/FixedSide.lean) give an explicit exponent for each prescribed metric constant. The [guide](Price-verification.md) also covers the inverse tradeoff and the estimates for a varying side.

## Failure of the square-root scale in metric cotype

For each real $q\ge2$ and $\beta>0$, a single separable real Banach space of Rademacher cotype $q$ forces

$$
\Gamma(1+M/\sqrt n)\gtrsim_{q,\beta}(\log n/\log\log n)^\beta
$$

for every sufficiently large dimension and every positive even side $M$ at which the metric cotype inequality holds with constant $\Gamma$. This holds for every probability distribution on ternary steps, including uniform signs. Start with `keep_the_noise` for the maps and `arbitrary_ternary_law` for the quantitative corollary. The [verification guide](Book-verification.md) explains where the proofs for $q=2$ and $q>2$ diverge and which estimates they share.

## The square-root exponent in metric cotype

Lean 4 formalisation of **Theorems 1 and 2** in *The square-root exponent in metric cotype*. Start with [Statement.lean](Statement.lean). Its theorem statements use ordinary sums, uniform expectations, Boolean signs and `ZMod`. They can be read without opening the proof modules.

For every $\delta>0$ there is $A=A(\delta)>0$ such that, for every $2\le q<\infty$ and $C\ge0$, there is $\Gamma=\Gamma(q,C,\delta)>0$ with the following property. For every real Banach space $X$ of Rademacher cotype $q$ with constant $C$, every $n\ge1$, every positive $m$ divisible by four with $m\ge A n^{1/2+\delta}$, and every $f:(\mathbb Z/m\mathbb Z)^n\to X$,

$$
\left(\sum_{j=1}^n \mathbb E_x \left\|f(x+\tfrac m2 e_j)-f(x)\right\|^q\right)^{1/q}
\le \Gamma m\left(\mathbb E_{x,\varepsilon}\left\|f(x+\varepsilon)-f(x)\right\|^q\right)^{1/q}.
$$

Here $x$ is uniform on the torus and $\varepsilon$ is an independent uniform sign vector. The result uses the sign-step convention. The exponent loss $\delta$ is strictly positive.

**Theorem 2.** For each real $q>2$ there exists one separable real Banach space with Rademacher cotype $q$ and constant at most $\pi$ in which any admissible positive even side satisfies

$
m\ \ge\ 2^{1-q/2}\,\Gamma^{-q/2}\sqrt n.
$

At $q=2$ the real line gives $m\ge\Gamma^{-1}\sqrt n$. The [v1.0.0 tag](https://github.com/BroadbentJim/lean-sharp-metric-cotype/tree/v1.0.0) contains the earlier upper-bound formalisation.

## What to review

- [`SharpMetricCotype.theorem1`](Statement.lean) places the threshold constant **before** the quantifiers over $q$ and $C$. The only geometric hypothesis is the displayed Rademacher cotype inequality for every finite family in the target. There is no assumption on smoothing.
- [`SharpMetricCotype.one_side`](Statement.lean) gives a positive multiple of four **at most** $(A+4)n^{1/2+\delta}$. It chooses this side before the space or map, by taking $m=4\lceil A n^{1/2+\delta}/4\rceil$.
- [`SharpMetricCotype.theorem2`](Statement.lean) chooses a single space before the dimension, side and constant. [`theorem2_real`](Statement.lean) includes the cotype identity for the scalar case.
- [Audit.lean](Audit.lean) prints definitions and axiom dependencies. It separately verifies the cotype convention and the denominators $2^n m^n$ for short steps and $m^n$ for long chords. The sum over the $n$ long chords is unnormalised.
- [Larger.lean](SharpMetricCotype/Larger.lean) proves the uniform threshold using only the cotype hypothesis. [Upper.lean](SharpMetricCotype/Upper.lean) supplies the two block estimates.

## Build and verify

Use [Elan](https://github.com/leanprover/elan) and Git. The project pins Lean `v4.36.0` and [Mathlib at fc4f59e5](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The committed Lake manifest pins the transitive dependencies. Run these commands from the project root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean SharpMetricCotype/Book/Audit.lean
lake env lean Trace.lean
lake env lean SharpMetricCotype/Price/Audit.lean
lake env lean TracePrice.lean
```

The cache step downloads compiled Mathlib dependencies. All project proofs are built locally. The audit should report only `propext`, `Classical.choice` and `Quot.sound` for each audited theorem. To replay each proof module separately with Lean's kernel, run the following from the repository root in Bash.

```sh
lake env bash scripts/replay.sh
```

The replay uses a fresh checker process per module and the existing imports. It is an additional check with Lean's own kernel.

## Proof map

All module links below refer to [SharpMetricCotype](SharpMetricCotype/).

| Paper | Lean modules | Main step |
| --- | --- | --- |
| pp. 1–2 | [Cube](SharpMetricCotype/Cube.lean), [Basic](SharpMetricCotype/Basic.lean), [Grid](SharpMetricCotype/Grid.lean), [Paths](SharpMetricCotype/Paths.lean), [Padding](SharpMetricCotype/Padding.lean), [Block](SharpMetricCotype/Block.lean), [Scale](SharpMetricCotype/Scale.lean), [Iteration](SharpMetricCotype/Iteration.lean) | Uniform signs, restriction to a translated subgrid, block induction and the exponent calculation |
| p. 3 | [EvenShifts](SharpMetricCotype/EvenShifts.lean), [Orbit](SharpMetricCotype/Orbit.lean), [Flows](SharpMetricCotype/Flows.lean), [Transport](SharpMetricCotype/Transport.lean) | Shift by even increments and retain signs in the sample space |
| p. 4 | [Reflection](SharpMetricCotype/Reflection.lean), [Masked](SharpMetricCotype/Masked.lean), [Aggregate](SharpMetricCotype/Aggregate.lean) | Reflect in a signed direction on $h^2$ blocks and sum the group estimates |
| p. 5 | [Offset](SharpMetricCotype/Offset.lean), [Rounded](SharpMetricCotype/Rounded.lean), [Scalar](SharpMetricCotype/Scalar.lean), [Joint](SharpMetricCotype/Joint.lean), [Advance](SharpMetricCotype/Advance.lean) | Integrate over a rounding cell and resample one Gaussian coordinate |
| p. 6 | [Growth](SharpMetricCotype/Growth.lean), [Chain](SharpMetricCotype/Chain.lean) | Compare the full average with the average omitting one block, then iterate |
| p. 7 | [Maximal](SharpMetricCotype/Maximal.lean), [Exchange](SharpMetricCotype/Exchange.lean), [Extract](SharpMetricCotype/Extract.lean), [Upper](SharpMetricCotype/Upper.lean), [Larger](SharpMetricCotype/Larger.lean) | Bound the approximation error, exchange signs, prove smoothing and pass to all larger sides |
| pp. 8–9 | [SignTest](SharpMetricCotype/SignTest.lean), [Radius](SharpMetricCotype/Radius.lean) | Prove the weighted one-radius estimate (12) |
| p. 9 | [Radii](SharpMetricCotype/Radii.lean), [Weight](SharpMetricCotype/Weight.lean), [MeasureNorm](SharpMetricCotype/MeasureNorm.lean), [FiniteModel](SharpMetricCotype/FiniteModel.lean) | Integrate over radii, prove cotype and construct the finite models |
| p. 9 | [Cyclic](SharpMetricCotype/Cyclic.lean), [DirectSum](SharpMetricCotype/DirectSum.lean), [Universal](SharpMetricCotype/Universal.lean), [Lower](SharpMetricCotype/Lower.lean) | Compute distances, take a separable closed span in the ℓq sum and derive the lower bound |

The paper uses probability norms. Internally, Lean's finite `PiLp` uses counting measure. The cardinality cancels by `sample_moment` and `orbit_power`. Some intermediate constants are relaxed. `Flow.hull` records the bounds on linear tests of translated vectors used in the convex averaging argument.

## Lower-bound proof and comparison with the manuscript

The formal proof uses the truncated norms of [Cheng and Liu, Section 2](https://arxiv.org/abs/2612.09743). It proves (12) by adapting their Lemma 2.3 to tests at different radii. The manuscript uses Gaussian hyperplanes for this step. For centred tests $|g_j|\le 1/2$ at radii $R/t_j$ and $\sum_j t_j^2=1$, the Lean proof uses

$
F_\varepsilon(x)=\operatorname{Im}\prod_j(1+\mathrm i\varepsilon_j t_j g_j(x)).
$

Averaging against the $j$th sign recovers $t_j g_j$ exactly. The product has modulus at most $\exp(1/4)$ and the difference of two products is bounded by $\exp(1/4)\sum_j t_j|g_j(x)-g_j(y)|$. This sum is at most $d(x,y)/R$. Thus $F_\varepsilon/\pi$ is an admissible centred test. Zero weights are allowed.

Lean integrates in inverse radius $u=1/R$ with density $u^{-1-\alpha}$. It normalises the point-mass map by the positive integral for unit distance. This gives precisely the snowflake distances for $\alpha=1-2/q$. The declaration `Lower.universal` in [Universal.lean](SharpMetricCotype/Universal.lean) supplies the common space before any torus is selected.

The sign-cube definitions were adapted from an earlier Enflo formalisation and are included in this repository. OpenAI Codex assisted extensively with proof development, Lean implementation and verification.
