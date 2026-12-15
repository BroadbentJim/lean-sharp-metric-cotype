import SharpMetricCotype.Gaussian.Projection
noncomputable section
open Finset Real MeasureTheory ProbabilityTheory
open scoped BigOperators Topology
namespace SharpMetricCotype.Gaussian
open Endpoint
variable {I : Type} [Fintype I] {J : Type} [Fintype J] {X : Type} [MeasurableSpace X]

structure Tilt (μ : Measure X) (T : X → X) (f : X → ℝ) : Prop where
  move : Measurable T
  meas : Measurable f
  density : μ.map T = μ.withDensity (fun x => ENNReal.ofReal (exp (f x)))

namespace Tilt
variable {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} {f : X → ℝ}
omit [IsProbabilityMeasure μ] in
lemma change (h : Tilt μ T f) (g : X → ℝ) (hg : Measurable g) :
    (∫ x, g (T x) ∂μ) = ∫ x, exp (f x)*g x ∂μ := by
  rw [← integral_map h.move.aemeasurable hg.aestronglyMeasurable,h.density,
    integral_withDensity_eq_integral_toReal_smul h.meas.exp.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (exp_pos _).le]
lemma unit (h : Tilt μ T f) : (∫ x, exp (f x) ∂μ) = 1 := by
  simpa using (h.change (fun _ => 1) measurable_const).symm
lemma finite (h : Tilt μ T f) : Integrable (fun x => exp (f x)) μ := by
  by_contra hn
  exact zero_ne_one ((integral_undef hn).symm.trans h.unit)
lemma product (ν : I → Measure X) [∀ i, IsProbabilityMeasure (ν i)]
    (U : I → X → X) (F : I → X → ℝ) (h : ∀ i, Tilt (ν i) (U i) (F i)) :
    Tilt (Measure.pi ν) (fun y i => U i (y i)) (fun y => ∑ i, F i (y i)) := by
  classical
  have (i : I) : IsProbabilityMeasure ((ν i).map (U i)) :=
    by constructor;rw [Measure.map_apply (h i).move MeasurableSet.univ,Set.preimage_univ,measure_univ]
  refine ⟨Measurable.of_eval (fun i => (h i).move.comp (measurable_pi_apply i)),
    Finset.measurable_sum _ (fun i _ => (h i).meas.comp (measurable_pi_apply i)),?_⟩
  have hh (ρ : I → Measure X) [∀ i, SigmaFinite (ρ i)] :
      (∫ y, exp (∑ i, F i (y i)) ∂Measure.pi ρ) = ∏ i, ∫ x, exp (F i x) ∂ρ i := by
    simp_rw [exp_sum]
    exact integral_fintype_prod_eq_prod (E := fun _ : I => X)
      (μ := ρ) (fun i x => exp (F i x))
  have hi : Integrable (fun y => exp (∑ i, F i (y i))) (Measure.pi ν) := by
    by_contra hn
    have he := hh ν
    rw [integral_undef hn,prod_eq_one fun i _ => (h i).unit] at he
    exact zero_ne_one he
  rw [Measure.pi_map_pi (f := U) (fun i => (h i).move.aemeasurable)]
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply' _,← ofReal_integral_eq_lintegral_ofReal
    hi.integrableOn (Filter.Eventually.of_forall fun _ => (exp_pos _).le),
    Measure.restrict_pi_pi,hh,ENNReal.ofReal_prod_of_nonneg
      (fun i _ => integral_nonneg fun _ => (exp_pos _).le)]
  refine prod_congr rfl fun i _ => ?_
  rw [(h i).density,withDensity_apply' _,← ofReal_integral_eq_lintegral_ofReal
    (h i).finite.integrableOn (Filter.Eventually.of_forall fun _ => (exp_pos _).le)]
end Tilt

def ratio (r v x : ℝ) := (2*x*v-v^2)/(2*r^2)
lemma tilt_real {r : ℝ} (hr : 0 < r) (v : ℝ) :
    Tilt (normal r) (fun x => x+v) (ratio r v) := by
  refine ⟨measurable_id.add_const _,by unfold ratio;fun_prop,?_⟩
  have hv : (⟨r^2,sq_nonneg r⟩ : NNReal) ≠ 0 :=
    fun he => (show 0 < r^2 by positivity).ne' (congrArg (fun z : NNReal => (z : ℝ)) he)
  let a : NNReal := ⟨r^2,sq_nonneg r⟩
  change (gaussianReal 0 a).map _ = (gaussianReal 0 a).withDensity _
  change a ≠ 0 at hv
  rw [gaussianReal_map_add_const v,zero_add,gaussianReal_of_var_ne_zero _ hv,
    gaussianReal_of_var_ne_zero _ hv,← withDensity_mul _ (measurable_gaussianPDF _ _)
    (by unfold ratio;fun_prop)]
  congr 1
  ext x
  rw [Pi.mul_apply,gaussianPDF,gaussianPDF,← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal,mul_assoc,← exp_add]
  congr 2
  simp only [ratio,show (a:ℝ) = r^2 by rfl]
  ring

end SharpMetricCotype.Gaussian
