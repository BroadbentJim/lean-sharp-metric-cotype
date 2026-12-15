import SharpMetricCotype.Gaussian.Tilt
noncomputable section
open Finset Real MeasureTheory ProbabilityTheory
open scoped BigOperators Topology
namespace SharpMetricCotype.Gaussian
open Endpoint
variable {I : Type} [Fintype I] {J : Type} [Fintype J] {X : Type} [MeasurableSpace X]

/-- Completing the square at half the translation gives a direct
comparison of expectations, without differentiating a density. -/
lemma hellinger {d : ℝ} (hd : 0 < d) (x : ℝ) :
    |exp x-1| ≤ (2/d+d/4)*(exp x+1)-4/d*exp (x/2) := by
  let u := exp (x/2)
  rw [show exp x = u^2 by rw [sq,← exp_add,show x/2+x/2 = x by ring]]
  change |u^2-1| ≤ (2/d+d/4)*(u^2+1)-4/d*u
  have h (z : ℝ) := sq_nonneg (4*(u-1)-z*(u+1))
  rw [abs_le]
  constructor <;> field_simp <;>
    linarith only [h d,h (-d),sq_nonneg (d*(u-1))]

lemma compare {μ : Measure X} [IsProbabilityMeasure μ] {T U : X → X} {f g : X → ℝ}
    {d E : ℝ} (h : Tilt μ T f) (h' : Tilt μ U g) (hd : 0 < d)
    (he : E ≤ d^2/8) (he' : ∀ x, f x/2 = -E+g x)
    (p : X → ℝ) (hm : Measurable p) (hp : ∀ x, |p x| ≤ 1) :
    |(∫ x, p (T x) ∂μ) - ∫ x, p x ∂μ| ≤ d := by
  have h1 := h.finite
  have h2 := h'.finite
  have h3 := Ranks.bounded μ hm hp
  have h4 : Integrable (fun x => exp (f x)*p x) μ :=
    h1.mono' ((h.meas.exp.mul hm).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
        exact mul_le_of_le_one_right (exp_pos _).le (hp x))
  let a := 2/d+d/4
  let b := 4/d*exp (-E)
  have ha : Integrable (fun x => exp (f x)+1) μ := h1.add (integrable_const (1:ℝ))
  rw [h.change p hm,← integral_sub h4 h3,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (h4.sub h3).norm ((ha.const_mul a).sub (h2.const_mul b)) ?_).trans ?_)
  swap
  · simp only [Pi.sub_apply]
    rw [integral_sub (ha.const_mul a) (h2.const_mul b),integral_const_mul,
      integral_const_mul,integral_add h1 (integrable_const _),h.unit,h'.unit,
      integral_const,probReal_univ,one_smul]
    unfold a b
    field_simp
    linarith [Real.add_one_le_exp (-E)]
  intro x
  simp only [Pi.sub_apply,Real.norm_eq_abs]
  rw [← sub_one_mul,abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (hp x)).trans ((hellinger hd _).trans_eq ?_)
  rw [he',exp_add,← mul_assoc]

end SharpMetricCotype.Gaussian
