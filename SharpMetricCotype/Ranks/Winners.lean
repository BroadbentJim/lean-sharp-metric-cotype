import SharpMetricCotype.Ranks.Scalar
noncomputable section
open Finset MeasureTheory Real
open scoped BigOperators Topology
namespace SharpMetricCotype.Ranks

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {ρ T : ℝ}

variable (hk : k+1 ≤ Fintype.card I) {x y : I → ℝ}

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Laplace μ ρ)

def tickets (hk : k+1 ≤ Fintype.card I) (μ : Measure ℝ) (ρ : ℝ) (x : I → ℝ) (i : I) :=
  ∫ z, award ρ (cut hk i (x+z)) (x i) ∂joint I μ
def score (hk : k+1 ≤ Fintype.card I) (μ : Measure ℝ) (ρ T : ℝ) (x : I → ℝ) (i : I) :=
  ∫ z, change ρ (cut hk i (x+z)) (max T (cut hk i (x+z))) (x i) ∂joint I μ
lemma ignored (i : I) (x z : I → ℝ) (u : ℝ) :
    cut hk i (x+Function.update z i u) = cut hk i (x+z) := by
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  exact cut_change hk i le_rfl (by intro j hj;simp [hj])

include hμ
lemma tickets_integrable (x : I → ℝ) (i : I) :
    Integrable (fun z => award ρ (cut hk i (x+z)) (x i)) (joint I μ) := by
  have := Q_cont ρ
  have := cut_cont hk i
  refine bounded _ (Continuous.measurable (by unfold award;fun_prop)) (a := 1) ?_
  intro z
  have h := award_bounds hμ (cut_nn hk i (x+z)) (x i)
  rw [abs_of_nonneg h.1]; exact h.2

lemma score_integrable (x : I → ℝ) (i : I) (T : ℝ) :
    Integrable (fun z => change ρ (cut hk i (x+z)) (max T (cut hk i (x+z))) (x i)) (joint I μ) := by
  have := Q_cont ρ
  have := cut_cont hk i
  refine bounded _ (Continuous.measurable (by unfold change;fun_prop)) (a := 1) ?_
  intro z
  exact (change_bound hμ.pos (le_max_right _ _) _).trans (award_bounds hμ (cut_nn hk i _) _).2

lemma tickets_bounds (x : I → ℝ) (i : I) :
    0 ≤ tickets hk μ ρ x i ∧ tickets hk μ ρ x i ≤ 1 := by
  refine ⟨integral_nonneg fun z => (award_bounds hμ (cut_nn hk i _) _).1,?_⟩
  exact (integral_mono (tickets_integrable hk hμ x i) (integrable_const (1:ℝ))
    (fun z => (award_bounds hμ (cut_nn hk i _) _).2)).trans (by simp)

lemma score_le (x : I → ℝ) (i : I) (T : ℝ) :
    |score hk μ ρ T x i| ≤ tickets hk μ ρ x i := by
  rw [score,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (score_integrable hk hμ x i T).norm (tickets_integrable hk hμ x i) ?_)
  intro z
  simp only [Real.norm_eq_abs]
  exact change_bound hμ.pos (le_max_right _ _) _

def wins (hk : k+1 ≤ Fintype.card I) (x : I → ℝ) (i : I) :=
  {z : I → ℝ | cut hk i (x+z) < |x i+z i|}

omit hμ in
lemma measurable_win (x : I → ℝ) (i : I) : MeasurableSet (wins hk x i) := by
  have := cut_cont hk i
  exact measurableSet_lt (Continuous.measurable (by fun_prop)) (by fun_prop)

omit hμ in
lemma win_int (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : I → ℝ) (i : I) :
    Integrable ((wins hk x i).indicator (1 : (I → ℝ) → ℝ)) (joint I μ) :=
  (integrable_const _).indicator (measurable_win hk x i)

lemma tickets_eq (x : I → ℝ) (i : I) :
    tickets hk μ ρ x i = ∫ z, (wins hk x i).indicator (1 : (I → ℝ) → ℝ) z ∂joint I μ := by
  rw [resample μ i _ (win_int hk μ x i)]
  apply integral_congr_ae
  filter_upwards with z
  let W := {u : ℝ | cut hk i (x+z) < |x i+u|}
  have he : (fun u => (wins hk x i).indicator (1 : (I → ℝ) → ℝ) (Function.update z i u)) =
      W.indicator (1 : ℝ → ℝ) := by
    ext u
    simp [Set.indicator,wins,ignored,W]
  change _ = ∫ u, (wins hk x i).indicator (1 : (I → ℝ) → ℝ) (Function.update z i u) ∂μ
  rw [he,integral_indicator_one (show MeasurableSet W from
    measurableSet_lt measurable_const (by fun_prop))]
  exact (award_eq hμ (cut_nn hk i _) _).symm

lemma tickets_total (x : I → ℝ) :
    ∑ i, tickets hk μ ρ x i ≤ ((k+1:ℕ):ℝ) := by
  simp_rw [tickets_eq hk hμ]
  rw [← integral_finsetSum _ (fun i _ => win_int hk μ x i)]
  refine le_trans (integral_mono (integrable_finsetSum _ (fun i _ => win_int hk μ x i))
    (integrable_const (((k+1:ℕ):ℝ))) ?_) (by simp)
  intro z
  let S := picks hk (x+z)
  calc
    _ ≤ ∑ i, if i ∈ S then (1:ℝ) else 0 := by
      refine sum_le_sum fun i _ => ?_
      by_cases hw : z ∈ wins hk x i
      · rw [Set.indicator_of_mem hw,ite_eq_left (show i ∈ S from winner hk _ _ hw)]
        exact le_rfl
      rw [Set.indicator_of_notMem hw];split <;> norm_num
    _ = _ := by simp [S,places]

lemma energy (x : I → ℝ) : ∑ i, (tickets hk μ ρ x i)^2 ≤ ((k+1:ℕ):ℝ) := by
  refine le_trans (sum_le_sum fun i _ => ?_) (tickets_total hk hμ x)
  rw [sq]
  exact mul_le_of_le_one_left (tickets_bounds hk hμ x i).1 (tickets_bounds hk hμ x i).2

end SharpMetricCotype.Ranks
