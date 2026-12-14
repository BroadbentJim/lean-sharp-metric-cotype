# The square-root exponent in metric cotype

Lean 4 formalisation of **Theorem 1** in *The square-root exponent in metric cotype*. Start with [Statement.lean](Statement.lean). Its two theorem statements use ordinary sums, uniform expectations, Boolean signs and `ZMod`. They can be read without opening the proof modules.

For every $\delta>0$ there is $A=A(\delta)>0$ such that, for every $2\le q<\infty$ and $C\ge0$, there is $\Gamma=\Gamma(q,C,\delta)>0$ with the following property. For every real Banach space $X$ of Rademacher cotype $q$ with constant $C$, every $n\ge1$, every positive $m$ divisible by four with $m\ge A n^{1/2+\delta}$, and every $f:(\mathbb Z/m\mathbb Z)^n\to X$,

$$
\left(\sum_{j=1}^n \mathbb E_x \left\|f(x+\tfrac m2 e_j)-f(x)\right\|^q\right)^{1/q}
\le \Gamma m\left(\mathbb E_{x,\varepsilon}\left\|f(x+\varepsilon)-f(x)\right\|^q\right)^{1/q}.
$$

Here $x$ is uniform on the torus and $\varepsilon$ is an independent uniform sign vector. The result uses the sign-step convention. The exponent loss $\delta$ is strictly positive. The paper's lower bound (Theorem 2) is outside this formalisation.

## What to review

- [`SharpMetricCotype.theorem1`](Statement.lean) places the threshold constant **before** the quantifiers over $q$ and $C$. The only geometric hypothesis is the displayed Rademacher cotype inequality for every finite family in the target. There is no assumption on smoothing.
- [`SharpMetricCotype.one_side`](Statement.lean) gives a positive multiple of four **at most** $(A+4)n^{1/2+\delta}$. It chooses this side before the space or map, by taking $m=4\lceil A n^{1/2+\delta}/4\rceil$.
- [Audit.lean](Audit.lean) prints definitions and axiom dependencies. It separately verifies the cotype convention and the denominators $2^n m^n$ for short steps and $m^n$ for long chords. The sum over the $n$ long chords is unnormalised.
- [Larger.lean](SharpMetricCotype/Larger.lean) proves the uniform threshold using only the cotype hypothesis. [Upper.lean](SharpMetricCotype/Upper.lean) supplies the two block estimates.

## Build and verify

Use [Elan](https://github.com/leanprover/elan) and Git. The project pins Lean `v4.36.0` and [Mathlib at fc4f59e5](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The committed Lake manifest pins the transitive dependencies.

```sh
git clone https://github.com/BroadbentJim/lean-sharp-metric-cotype.git
cd lean-sharp-metric-cotype
lake exe cache get
lake build
lake env lean Audit.lean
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

The paper uses probability norms. Internally, Lean's finite `PiLp` uses counting measure. The cardinality cancels by `sample_moment` and `orbit_power`. Some intermediate constants are relaxed. `Flow.hull` records the bounds on linear tests of translated vectors used in the convex averaging argument.

The sign-cube definitions were adapted from an earlier Enflo formalisation and are included in this repository. OpenAI Codex assisted extensively with proof development, Lean implementation and verification.
