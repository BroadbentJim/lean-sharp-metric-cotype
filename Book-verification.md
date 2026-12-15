# Failure of the square-root scale in metric cotype

**Start with [Statement.lean](SharpMetricCotype/Book/Statement.lean).** The last declaration, `SharpMetricCotype.keep_the_noise`, spells out the first-page theorem in ordinary finite sums. Its only hypotheses are $2\le q$ and $0<\beta$, for real $q,\beta$. The space comes before the dimension quantifier. The half-turn estimate and every ternary step estimate hold pointwise, for every sufficiently large dimension. The constant multiplying the first moment is exactly

$$
2^{1+\alpha} B^\beta,\qquad \alpha=1-2/q,\qquad
B=\begin{cases}2&q=2,\\q/2+2&q>2.\end{cases}
$$

The preceding theorem `gaussian_transport` uses the longer [EndpointConclusion](SharpMetricCotype/Combination/Common.lean). This includes the same bound for the $q$-th moment and the consequence for **every positive even side** $M$. For either the sign or the ternary law, the metric inequality on all maps implies

$$
\Gamma(1+M/\sqrt n)\ \ge\ \frac{1}{8D}
\left(\frac{\log\log n}{\log n}\right)^{-\beta}.
$$

**Arbitrary probability distributions.** [Consequences.lean](SharpMetricCotype/Book/Consequences.lean) proves the full corollary in `arbitrary_ternary_law`. For each sufficiently large $n$ and positive even $M$, it selects one rounded map before quantifying over $\Gamma$ and all real weights $p(u)\ge0$ with $\sum_u p(u)=1$ on $\{-1,0,1\}^n$. If that map satisfies the weighted inequality, the displayed lower bound follows with $c=1/(8D)$. This covers irrational weights and dependence between step coordinates. The point of the torus is still sampled uniformly and independently of the step.

The proof uses `weighted_necessary`. A weighted mean of the costs is at most their largest value, so it suffices to apply the single-step estimate to a maximising step. The witness map is independent of which step maximises the cost.

**Other consequences.** `logarithmic_gain` takes $\beta=2p$ to give $(\log n)^{-p}$ for any real $p>0$. `no_fixed_multiple` keeps the original cotype constant for every $\beta>0$. For each fixed $\Gamma\ge0$ and $A>0$, every sufficiently large $n$ and every positive even $M\le A\sqrt n$ admit a **single** map that violates the metric inequality for all uniform finite samplings of ternary steps simultaneously. This includes the two laws above. The map may depend on $n$ and $M$, while the space is independent of $\Gamma,A,n,M$.

The hypotheses on $M$ exclude zero. In the internal encoding, `none` is zero, `some true` is $+1$, and `some false` is $-1$. The first-page statement quantifies directly over vectors with entries in $\{-1,0,1\}$.

## Reproduce the checks

Lean is pinned to 4.36.0 and Mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From the repository root, with Lean and Lake available and access to the pinned dependencies, run

~~~sh
lake exe cache get
lake build
lake env lean SharpMetricCotype/Book/Audit.lean
lake env lean Trace.lean
lake env bash scripts/replay.sh
~~~

The [audit](SharpMetricCotype/Book/Audit.lean) prints the full public statement and the axioms of both branches and selected intermediate results. Expect `propext`, `Classical.choice` and `Quot.sound`. [Trace.lean](Trace.lean) checks for specific constants in the two proof dependencies. The final command replays local declarations one module per process, using `leanchecker` from the pinned Lean installation. Use `lake build SharpMetricCotype.Book.Audit` to build just this proof and its dependencies.

## How the formal proof relates to the paper

The theorem, both named lemmas and the every-even-side implication are proved. The proof follows the revised ranks, observation, field and envelope arguments with the modifications described below. The optional real interpolation discussion in §6 is outside the verification. No ordered words or jet construction is needed.

| Part | Formal entry points |
| --- | --- |
| §1, product and cotype | [Product](SharpMetricCotype/Combination/Product.lean), [Budget](SharpMetricCotype/Combination/Budget.lean), [Combine](SharpMetricCotype/Endpoint/Combine.lean) |
| §1, sparse reading | [Threshold](SharpMetricCotype/Endpoint/Threshold.lean), [Box](SharpMetricCotype/Endpoint/Box.lean), [Lattice](SharpMetricCotype/Book/Lattice.lean) |
| §2, noisy ranks and score | [Noisy ranks](SharpMetricCotype/Ranks/Statement.lean), [Density](SharpMetricCotype/Ranks/Density.lean), [Score](SharpMetricCotype/Gaussian/Score.lean) |
| §2, observation and choice | [Observation](SharpMetricCotype/Gaussian/Statement.lean), [Setup](SharpMetricCotype/Gaussian/Scale.lean), [Fixed list](SharpMetricCotype/Gaussian/List.lean), [Powers](SharpMetricCotype/Gaussian/Power.lean), [Choice](SharpMetricCotype/Gaussian/Weights.lean) |
| §3, common fields | [Fields](SharpMetricCotype/Book/Fields.lean), [Blend](SharpMetricCotype/Book/Blend.lean), [Averaging](SharpMetricCotype/Book/Averaging.lean), [Passage](SharpMetricCotype/Book/Passage.lean), [Lift](SharpMetricCotype/Book/Lift.lean) |
| §4, lengths | [Translation](SharpMetricCotype/Gaussian/Translation.lean), [Construction](SharpMetricCotype/Book/Construction.lean), [Lengths](SharpMetricCotype/Book/Lengths.lean), [Finite space](SharpMetricCotype/Book/Finite.lean) |
| §4, rate | [Powers](SharpMetricCotype/Book/Powers.lean), [Depth](SharpMetricCotype/Book/Depth.lean), [Scales](SharpMetricCotype/Book/Scales.lean), [Fit](SharpMetricCotype/Book/Fit.lean), [Above](SharpMetricCotype/Book/Above.lean) |
| §5, Gaussian envelope | [Cubature](SharpMetricCotype/Gaussian/Cubature.lean), [Table](SharpMetricCotype/Gaussian/Table.lean), [Affinity](SharpMetricCotype/Gaussian/Affinity.lean), [Selection](SharpMetricCotype/Endpoint/Selector.lean), [Lift](SharpMetricCotype/Gaussian/Endpoint.lean), [Endpoint](SharpMetricCotype/Book/Two.lean) |
| §5, common passage | [Assembly](SharpMetricCotype/Endpoint/Assembly.lean), [Rounding](SharpMetricCotype/Endpoint/Rounding.lean), [Obstruction](SharpMetricCotype/Endpoint/Obstruction.lean) |

### Above two

1. **Noisy ranks.** The independent Laplace noises have the explicit density in `Ranks.noise`. Lean uses $s=k+1$ to keep the denominator positive. Conditional on all coordinates but one, the varying term is a capped excess above the $s$-th competing absolute value. Integration gives its derivative as a difference of tails. Strict winners occupy at most $s$ places, which is all the estimates need even at ties. The proof passes to the full Fréchet derivative by telescoping coordinates and controlling the remainder. [Ranks.noisy_ranks](SharpMetricCotype/Ranks/Statement.lean) includes continuous differentiability, the two gradient bounds, the modulus $8/(\rho\sqrt{s})$, the minimum and gradient at zero, and the approximation error. `Gaussian.scores` uses $\rho=\tau/(16L)$ and gives the factor $1024$ in the gradient modulus.

2. **The shared Gaussian.** [Gaussian.observation](SharpMetricCotype/Gaussian/Statement.lean) uses offsets $w=x-c$ and the product of centred Gaussian laws. It holds for every intercept in $[1,2]$. The score cut is at four. Positive height implies strictly fewer than $s$ large coordinates at each resolution. The intercept-one height is supported where the intercept-two height equals one. The general list estimate `Setup.estimate` even allows repeated centres via arbitrary offsets. Its hypotheses are collected in `Setup`, including $4n\le e^L$, $L\ge 65536$, $K\le L$ and $1/n\le\eta\Delta$. [Scales](SharpMetricCotype/Book/Scales.lean) discharges them for the actual construction.

   The proof uses [exponential moments](SharpMetricCotype/Gaussian/Projection.lean) for the two projections from each block. A Gaussian projection with standard deviation at most $t$ is bounded by $Lt/90$ outside a set with an integrable majorant of mean at most $2e^{-4L}$. It suffices to sum these majorants over the fixed list. After multiplication by $L^2$ the exceptional cost is at most $\eta\Delta/2$ and the common error at most $23\eta\Delta/2$. The unmoved cost is $8\Delta\sum_{a\notin I}D_a$. This proves the stated constant twelve without any independence between centres.

3. **Power weights.** There is a short proof of the exact $2e^2L$ variation bound. Orient the comparison so $A=\sum f_i^L\ge\sum g_i^L$. The total normalised mass on the $f$ side is then larger. The variation is at most twice the sum of the positive differences, each bounded by $L f_i^{L-1}\|f-g\|_\infty/\max(1,A)$. Substituting $y=e^{-2}$ in the same tangent inequality $x^L-y^L\le Lx^{L-1}(x-y)$ gives
   $$
   e^{-2}\sum_i L f_i^{L-1}\le |C|e^{-2L}+(L-1)A\le L\max(1,A).
   $$
   This handles the change of denominator at one and zero entries. An empty field list has zero weight.

4. **Combine before averaging.** The position and reading sets are finite. The reading set consists of the whole box grid. All observation variables stay Borel and the comparison has an integrable upper bound common to every reading. In [Average](SharpMetricCotype/Book/Average.lean) integration is extended algebraically to a linear map so that finite linear identities can be used on the ambient space of fields. All analytic uses require integrability. The estimates thus hold for ordinary Gaussian expectations independently of that extension. A common operator acts on the sign product and each individual field. The first passage goes to scale $2u$ with error $4\eta$ at scale $u_i/\eta$. At the terminal level no reading variation remains.

5. **Translation and smoothing.** Translating the Gaussian is charged once. [Tilt](SharpMetricCotype/Gaussian/Tilt.lean) proves the change-of-density formula by finite products. Completing the square at half the translation yields [the Hellinger estimate](SharpMetricCotype/Gaussian/Hellinger.lean). With actual standard deviations $2r_a$ the cost is at most $\sum_{a\in I}1/r_a$. For the distinct operation of smoothing the reading, the square code uses the grid of spacing $1/b$. A discrete kernel with tent-shaped square root implements the sparse smoothing bound. The operator is defined at every reading used by the construction. No continuous bump or measurable choice of a representative at each scale is needed.

6. **Parameters and normalisation.** Write $x=\log n$. The checked schedule takes $L=x^2$ to leave slack, $\eta=x^{-h}$, $M_j=x^{m_j}$ and $\tau_j=x^{-u_j}$ with $u_j=m_j+h$. The exponents are
   $$
   v_j=\frac{\alpha(u_j+4)+h}{1-\alpha},\quad
   r_j=x^{v_j},\quad \ell_j=1+v_j+2u_j+h+10,\quad
   s_j=\lceil(x^{\ell_j})^2\rceil.
   $$
   Thus $D_j=L^2/\tau_j$ and $r_j^{\alpha-1}D_j^\alpha=\eta$. The coefficient of $m_j$ in $1+\ell_j+u_j$ is exactly $3+\alpha/(1-\alpha)=q/2+2$. The proof chooses $m_j=C(B^j-1)$ and a depth with $B^K$ of order $x/\log x$. The multiplicative constant is absorbed into $D$. The first-moment cotype constant stays $2^{1+\alpha}B^\beta$.

   The scale density in Lean is $u^{-1-\alpha}$. The terminal profile is repeated out to $T\ge K$ with $\lambda^T\le\Delta^\alpha\lambda^K$, and the total variation term is $10\lambda^T/\alpha$. Here $\lambda=B^{-\beta}$. The witness reads one and zero. The common finite-space lemma only asks for a gap of $1/4$ and uses the point map $4\alpha\delta_x$. These choices keep the long distance at least one and change only the short-distance prefactor.

### The endpoint

Here the Gaussian family can be reduced to a **finite table with exact identities**. This lets the envelope and centre selection arguments use finite sums. The table does not purport to integrate every measurable field exactly.

Let $X_x$ be the grid position in integer units. For a centred product Gaussian of width $r$, write $L_a(w)$ for the likelihood ratio of its translate by $a$. The finite family of probes consists of

$$
a_{xyz}=X_x+(X_z-X_y)/2.
$$

It contains every centre and every midpoint. Each likelihood has mean one. For a family of $N$ likelihoods, let $S$ be their sum. Under the probability measure of density $S/N$ the vector of proportions $(L_a/S)_a$ has mean $(1/N,\ldots,1/N)$. Its range lies in the unit cube. The convex hull of the closure is compact by [Carathéodory's theorem](SharpMetricCotype/Gaussian/Compact.lean), so the mean is an actual finite convex combination. Absorb the coefficients and $N$ into the rows. The resulting nonnegative table $p_w(a)$ has column sums one and satisfies every closed relation valid for nonnegative multiples of likelihood vectors. Atoms in the closure are allowed.

Write $p_w(x)$ for the centre column and $d_{xy}=\|X_x-X_y\|_2^2$. The following two identities survive this operation.
$$
\begin{aligned}
 p_w(x)p_w(y)&=\left(e^{-d_{xy}/(8r^2)}p_w(a_{xxy})\right)^2,\\
 p_w(x)^2p_w(z)&=
 \left(e^{(2d_{xy}-2d_{xz}+d_{yz})/(8r^2)}p_w(a_{xyz})\right)^2p_w(y).
\end{aligned}
$$
The first gives the exact Gaussian affinity for the roots $b_x(w)=\sqrt{p_w(x)}$. For the second, choose a centre with greatest likelihood in the selected list. Where $z$ beats $y$, cancel $p_w(z)$ using $p_w(y)\le p_w(z)$. If $p_w(z)=0$, the same identity with the triple $(x,z,x)$ forces $p_w(x)=0$. Summing bounds the probability of the comparison by the single exponential in the second line. If $d_{xy}\le R^2$ and $d_{xz}>16R^2$, then $d_{yz}\le 3d_{xy}+3d_{xz}/2$. Hence the probability is at most $\eta^4/2$ whenever $e^{-R^2/(8r^2)}\le\eta^2/2$. The existing packing argument now gives exactly the required $\eta$ bound on the exceptional weighted mass.

The finite construction uses $w=(\log n/\log\log n)^\beta$, $\eta=1/w$, $r=\lceil bw\rceil$ in grid units and the sufficient radius $R=8r/\eta^2$. The larger radius only changes the fixed polynomial in the resolution recurrence. Its power of the preceding slope remains two. The terminal variation weight is $100(\eta+\lambda^T)/(1-\lambda)$ with $\lambda=2^{-\beta}$. The lifting and short-distance estimates use $6\eta$. The [weighted argument](SharpMetricCotype/Combination/Two.lean) gives cotype constant $2/\lambda$.

### What the verification certifies

The public theorem has a complete Lean proof. The executable checks concern the precise statements in the linked files. They certify the mathematical results with the above proof choices. In particular the endpoint is a finite Gaussian calculation, and the smoothing estimates concern the grid used in the construction. The original continuous-field calculation at two and the standalone continuous bump calculation are not separately claimed as Lean theorems.
