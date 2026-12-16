import SharpMetricCotype.Price.FixedSide
import SharpMetricCotype.Price.Coefficients
import SharpMetricCotype.Price.Subpower

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

/-! Public statements for *The price of the square-root exponent in metric cotype*.
See Definitions for the order of quantifiers and norm_iff for the norm convention. -/
open Endpoint Filter Topology Real

/-- The same ceiling occurs on both sides, including exact reciprocal integers. -/
theorem endpoint {C δ : ℝ} (hC : sqrt 2 < C) (hd : 0 < δ) :
    let p := ⌈1/(2*δ)⌉₊
    (C/sqrt 2)^p / 44 ≤ price 2 C δ ∧ price 2 C δ ≤ 2*exp 3*C^p :=
  price_two hC hd

/-- The upper and lower powers supplied by the two constructions. -/
theorem above_two {q C : ℝ} (hq : 2 < q) (hc : 2*sqrt (exp 1) < C) :
    let F := fun δ : ℝ => log (price q C δ)/log (1/δ)
    log (C/(2*sqrt (exp 1)))/log (1+q/2) ≤ liminf F (𝓝[>] (0:ℝ)) ∧
    liminf F (𝓝[>] (0:ℝ)) ≤ limsup F (𝓝[>] (0:ℝ)) ∧
    limsup F (𝓝[>] (0:ℝ)) ≤ log C/log (q/2) := by
  rw [← liftCost_sqrt] at hc ⊢
  exact price_above_two hq hc

end SharpMetricCotype.Price
