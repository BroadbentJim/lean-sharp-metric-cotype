import SharpMetricCotype.Ranks.Winners
noncomputable section
open Finset MeasureTheory Real
open scoped BigOperators Topology
namespace SharpMetricCotype.Ranks

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {ρ T : ℝ}

variable (hk : k+1 ≤ Fintype.card I) {x y : I → ℝ}

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Laplace μ ρ)

lemma max_move {a b d : ℝ} (h : |a-b| ≤ d) (T : ℝ) :
    |max T a-max T b| ≤ d := by
  have h' := abs_le.mp h
  simp only [max_def,abs_le]
  split_ifs <;> constructor <;> linarith [abs_nonneg (a-b)]

include hμ
lemma local_score {d : ℝ} (hd : 2*d/ρ ≤ 1) (h : ∀ j, |y j-x j| ≤ d) (i : I) (T : ℝ) :
    |score hk μ ρ T y i-score hk μ ρ T x i| ≤ 8*d/ρ * tickets hk μ ρ x i := by
  rw [score,score,← integral_sub (score_integrable hk hμ y i T) (score_integrable hk hμ x i T),
    tickets,← integral_const_mul,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    ((score_integrable hk hμ y i T).sub (score_integrable hk hμ x i T)).norm
    ((tickets_integrable hk hμ x i).const_mul _) ?_)
  intro z
  simp only [Real.norm_eq_abs]
  have he : |cut hk i (y+z)-cut hk i (x+z)| ≤ d := by
    apply cut_change hk i ((abs_nonneg _).trans (h i))
    intro j _
    simpa using h j
  exact change_move hμ.pos hd he (max_move he _) (h i) (le_max_right _ _)

lemma score_energy (T : ℝ) (x : I → ℝ) :
    ∑ i, score hk μ ρ T x i ^ 2 ≤ ((k+1:ℕ):ℝ) := by
  refine le_trans (sum_le_sum fun i _ => ?_) (energy hk hμ x)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (score_le hk hμ x i T) 2

lemma score_energy_move (T : ℝ) (x y : I → ℝ) :
    ∑ i, (score hk μ ρ T y i - score hk μ ρ T x i)^2 ≤
      (8*‖y-x‖/ρ)^2 * ((k+1:ℕ):ℝ) := by
  rcases le_total (2*‖y-x‖/ρ) 1 with hd|hd
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (energy hk hμ x) (sq_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h := local_score hk hμ hd (y := y) (x := x)
      (fun j => norm_le_pi_norm (y-x) j) i T
    simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have h2 : 4 ≤ (8*‖y-x‖/ρ)^2 := by
    rw [show 8*‖y-x‖/ρ = 4*(2*‖y-x‖/ρ) by ring]
    nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))
  calc
    _ ≤ ∑ i, (2*score hk μ ρ T y i^2+2*score hk μ ρ T x i^2) := by
      exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (score hk μ ρ T y i + score hk μ ρ T x i)]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      linarith only [score_energy hk hμ T x,score_energy hk hμ T y]

lemma score_move (T : ℝ) (x y : I → ℝ) (i : I) :
    |score hk μ ρ T y i - score hk μ ρ T x i| ≤ 8*‖y-x‖/ρ := by
  rcases le_total (2*‖y-x‖/ρ) 1 with hd|hd
  · have := hμ.pos
    exact (local_score hk hμ hd (y := y) (x := x)
      (fun j => norm_le_pi_norm (y-x) j) i T).trans
        (mul_le_of_le_one_right (by positivity) (tickets_bounds hk hμ _ _).2)
  refine (abs_sub _ _).trans ?_
  rw [show 8*‖y-x‖/ρ = 4*(2*‖y-x‖/ρ) by ring]
  linarith [(score_le hk hμ x i T).trans (tickets_bounds hk hμ _ _).2,
    (score_le hk hμ y i T).trans (tickets_bounds hk hμ _ _).2]

end SharpMetricCotype.Ranks
