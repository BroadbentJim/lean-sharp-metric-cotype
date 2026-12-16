# Verifying the price bounds

Import [SharpMetricCotype.Price.Statement](SharpMetricCotype/Price/Statement.lean) and open `SharpMetricCotype.Price`. Start with `endpoint` and `above_two`. Both statements use [`price`](SharpMetricCotype/Price/Definitions.lean), the infimum over nonnegative feasible constants. The bounds leave the leading coefficient at two and the optimal power above two open.

Tag `3.0.0` contains the proofs for *The price of the square-root exponent in metric cotype*. [FixedSide](SharpMetricCotype/Price/FixedSide.lean) gives the fixed-constant corollary for the same space at every depth. For $q>2$, the side prefactor 4 permits the boundary exponent $\delta_K$ itself. For an arbitrary prefactor, [`higher_laws`](SharpMetricCotype/Price/Laws.lean) uses the strict inequality $\delta<\delta_K$.

## What the statements quantify over

* `Feasible q C δ Γ` fixes a finite positive side prefactor $A$. For each positive dimension it chooses a positive multiple of four $m\le A n^{1/2+\delta}$ before quantifying over spaces.
* [`Endpoint.First`](SharpMetricCotype/Endpoint/Assembly.lean) is the first-moment Rademacher inequality. The price uses real Banach spaces in `Type`. The block lemma takes the moment version of cotype. The upper iteration supplies it from the first-moment hypothesis.
* [`norm_iff`](SharpMetricCotype/Price/Results.lean) identifies the moment constant $\Gamma^q$ with the norm constant $\Gamma$, including zero short energy. The long chords are summed over coordinates. The short steps in the definition of the price are uniform signs.
* [`excludes`](SharpMetricCotype/Price/Laws.lean) applies to every smaller nonnegative constant and every positive prefactor. Eventually in the dimension, every positive **even** side under the cap admits one function that violates the inequality for **all** nonnegative real weights summing to one on the ternary steps. The weights are independent of the base point. At each fixed set of cotype parameters, `two_laws` and `higher_laws` choose one space before all these choices. Reflexivity means surjectivity of the canonical map to the continuous bidual.

## Where to read the proofs

| Question | Entry points |
| --- | --- |
| How does the sharp upper constant survive iteration? | [Marked orders](SharpMetricCotype/Price/Marker.lean), [signed faces](SharpMetricCotype/Price/Faces.lean), [block step](SharpMetricCotype/Price/Recurrence.lean), [iteration](SharpMetricCotype/Price/Iteration.lean) |
| Which side is obtained? | [`upper_side` and `upper_fast`](SharpMetricCotype/Price/Upper.lean), [transfer](SharpMetricCotype/Price/Transfer.lean), [`upper_all` and `two_all`](SharpMetricCotype/Price/Results.lean), [exact higher step count](SharpMetricCotype/Price/Steps.lean) |
| What do the two obstructions share? | [Weighted shift](SharpMetricCotype/Price/Pool.lean), [cotype](SharpMetricCotype/Price/Cotype.lean), [finite-dimensional norms](SharpMetricCotype/Price/Bundle.lean), [rounding and arbitrary laws](SharpMetricCotype/Price/Obstruction.lean) |
| Why does the same ceiling work at two? | [Common coordinates](SharpMetricCotype/Price/Selection.lean), [readings](SharpMetricCotype/Price/Reading.lean), [finite pieces](SharpMetricCotype/Price/TwoPiece.lean), [eventual fit](SharpMetricCotype/Price/Fit.lean), [strict count](SharpMetricCotype/Price/TwoPrice.lean) |
| What changes above two? | [Staggered grids](SharpMetricCotype/Price/Grids.lean), [channel projections](SharpMetricCotype/Price/Channel.lean), [same-scale lift](SharpMetricCotype/Price/Residual.lean), [terminal reading](SharpMetricCotype/Price/Short.lean), [half-turn](SharpMetricCotype/Price/Far.lean) |
| How do the bounds close? | [Aggregation](SharpMetricCotype/Price/Aggregate.lean), [power schedule](SharpMetricCotype/Price/Design.lean), [edge costs](SharpMetricCotype/Price/Costs.lean), [eventual construction](SharpMetricCotype/Price/HigherPiece.lean), [slopes](SharpMetricCotype/Price/Slopes.lean), [logarithmic limits](SharpMetricCotype/Price/HigherPrice.lean) |
| Where is the single space constructed? | [Finite truncations](SharpMetricCotype/Price/Truncate.lean), [bidual and separability](SharpMetricCotype/Price/Reflexive.lean), [assembly](SharpMetricCotype/Price/Witness.lean), [higher witness](SharpMetricCotype/Price/Slopes.lean) |
| What if the constant or the side is prescribed? | [Inverse tradeoff](SharpMetricCotype/Price/Fixed.lean), [subpower impossibility](SharpMetricCotype/Price/Subpower.lean), [finite side estimates](SharpMetricCotype/Price/Side.lean), [order](SharpMetricCotype/Price/Window.lean), [coefficients](SharpMetricCotype/Price/Coefficients.lean) |

## Proof choices

**Upper bound.** The face lemma uses $\theta=1/(p+1)$ for positive integer $p$, exactly the family needed for both schedules. Tagged finite sets implement the draws. After applying a norming functional, a finite Lipschitz extension and a common marked order give the signed estimate. The new `Price.block_step` retains the additive term before taking the next step. The transfer factor $1+2m/M$ works in either order of the two sides.

**At two.** The two-bit reading uses finite sums. [`sharpKhintchine`](SharpMetricCotype/Price/EvenVariance.lean) derives the factor $\sqrt 2$ from the variance inequality for even functions on the Boolean cube. The last level reads all coordinates, so only $K-1$ increases in the sparse coordinate count need to fit. The last level has weight $\lambda^K/(1-\lambda)$. With $K=\lceil1/(2\delta)\rceil$ the strict inequality $2\delta(K-1)<1$ still holds at reciprocal integers. The proof of `two_laws` uses this slack for an arbitrary fixed side prefactor.

**Above two.** The position estimates use the existing measurable Gaussian noisy-rank construction. The staggered reading maps are defined on all real inputs. Their checked movement bound is twice the period, and the gate inequality pays this factor. The level-zero test starts at the endpoint with the larger coordinate. Negating the test handles the other orientation. The integrated profiles use density $u^{-1-\alpha}$. Scaling the point-mass map by $4\alpha$ restores the paper's normalization.

For $\rho=2/q$, $\alpha=1-\rho$ and $B=1+1/\rho$, `Design` uses the variable $x=n^{\rho/(192 B^K)}$. It sets the observation parameter to $x^2$ and $\eta=x^{-6}$. The power used for the sparse count is chosen to fit the existing Gaussian estimate. The depth base $B$, the excess $\delta_K=\min(\alpha,\rho)/(128 B^K)$ and the stated price constants are unchanged. The lift preserves the main scale. Its residual is charged to the auxiliary profile. The terminal cap alone contributes to the leading short-step term.

## Reproducing the checks

Run from the repository root with its pinned Lean and mathlib versions and a populated dependency cache.

~~~sh
lake build
lake env lean SharpMetricCotype/Price/Audit.lean
lake env lean TracePrice.lean
lake env bash scripts/replay.sh
~~~

The [audit](SharpMetricCotype/Price/Audit.lean) prints the public types and checks the axiom dependencies. Each audited declaration should list only `propext`, `Classical.choice` and `Quot.sound`. The [trace](TracePrice.lean) follows project constants referenced by proof terms and types. It checks that the upper bounds bypass the older relaxed recurrence, that the two finite constructions share the weighted summation argument, and that the higher proof uses the projected lift. It also checks the common witness assembly. The replay script runs a fresh Lean checker process for each module. This uses Lean's own kernel.
