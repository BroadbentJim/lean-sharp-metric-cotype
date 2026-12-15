import SharpMetricCotype.Book.Consequences

open SharpMetricCotype
open scoped BigOperators
#check SharpMetricCotype.keep_the_noise
#print axioms SharpMetricCotype.keep_the_noise
#print axioms SharpMetricCotype.logarithmic_gain
#print axioms SharpMetricCotype.no_fixed_multiple
#check SharpMetricCotype.arbitrary_ternary_law
#print axioms SharpMetricCotype.arbitrary_ternary_law
#print axioms SharpMetricCotype.gaussian_transport
#print axioms SharpMetricCotype.gaussian_two
#print axioms SharpMetricCotype.gaussian_above_two
#print axioms SharpMetricCotype.Ranks.noisy_ranks
#print axioms SharpMetricCotype.Gaussian.observation
#print axioms SharpMetricCotype.Gaussian.Powers.choice
#print axioms SharpMetricCotype.Gaussian.translate
#print axioms SharpMetricCotype.Gaussian.Square.table
#print axioms SharpMetricCotype.Gaussian.Square.Data.beat
#print axioms SharpMetricCotype.Book.Schedule.construct
#print axioms SharpMetricCotype.Book.Model.first
#print axioms SharpMetricCotype.Book.Model.last
#print axioms SharpMetricCotype.Book.Parameters.eventually_size

namespace GaussianAudit
example {X : Type} [NormedAddCommGroup X] {n m : ℕ} [NeZero m]
    (f : (Fin n → ZMod m) → X) (q : ℝ) :
    (𝔼 u : Fin n → Option Bool, 𝔼 x : Fin n → ZMod m,
      ‖f (x + (fun j => Endpoint.inc m (u j))) - f x‖ ^ q) =
    (∑ u : Fin n → Option Bool, ∑ x : Fin n → ZMod m,
      ‖f (x + (fun j => Endpoint.inc m (u j))) - f x‖ ^ q) /
        ((3:ℝ)^n*(m:ℝ)^n) := by
  simp only [Finset.expect_eq_sum_div_card,Finset.card_univ,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_option,Fintype.card_bool,ZMod.card,Nat.cast_pow,
    ← Finset.sum_div]
  rw [div_div,mul_comm]
  norm_num
end GaussianAudit
