module

public import SharpMetricCotype.Rounded

@[expose] public section
noncomputable section
namespace SharpMetricCotype
open MeasureTheory ProbabilityTheory Finset Enflo
open scoped ENNReal BigOperators RealInnerProductSpace

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {k n m : ℕ} {h K A q : ℝ}

abbrev gauss := gaussianReal 0 1
def firstMoment := ∫ x : ℝ, |x| ∂gauss

theorem gauss_int : Integrable (fun x : ℝ => x) gauss := IsGaussian.integrable_id

theorem firstMoment_nonneg : 0 ≤ firstMoment :=
  integral_nonneg (fun _ => abs_nonneg _)

theorem scalar_error {F : ℝ → Y} (hF : StronglyMeasurable F) (ha : ∀ x, ‖F x‖ ≤ A)
    (hh : 0 < h) (_hK : 0 ≤ K)
    (hd : ∀ x t, t ∈ Set.Icc 0 (1/h) → ‖F (x+t) - F x‖ ≤ K) :
    ‖(∫ x, F (x+1/h) - F x ∂gauss) - ∫ x, (x/h) • F x ∂gauss‖ ≤
      (1/h) * (firstMoment*K) := by
  have h0 : 0 ≤ 1/h := by positivity
  let S := fun t : ℝ => ∫ x : ℝ, x • F (x+t) ∂gauss
  have hs (t : ℝ) : Integrable (fun x : ℝ => x • F (x+t)) gauss := by
    apply (gauss_int.norm.mul_const A).mono'
      (stronglyMeasurable_id.smul (hF.comp_measurable (measurable_id.add_const t))).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      change ‖x • F (x+t)‖ ≤ ‖x‖ * A
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (ha _) (norm_nonneg _)
  have he : (∫ x, F (x+1/h) - F x ∂gauss) = ∫ t in (0:ℝ)..(1/h), S t := by
    unfold S gauss
    simp_rw [integral_gaussianReal_eq_integral_smul (one_ne_zero), smul_smul]
    simpa only [mul_comm] using (offset_identity h0 hF ha).symm
  have hv : (∫ x, (x/h) • F x ∂gauss) = ∫ _t in (0:ℝ)..(1/h), S 0 := by
    simp only [S, add_zero, intervalIntegral.integral_const, sub_zero, div_eq_inv_mul,
      mul_one, mul_smul, integral_smul]
  have hb (t : ℝ) (ht : t ∈ Set.Icc 0 (1/h)) : ‖S t - S 0‖ ≤ firstMoment*K := by
    unfold S
    rw [← integral_sub (hs t) (hs 0)]
    have hm := gauss_int.abs.mul_const K
    rw [firstMoment, ← integral_mul_const]
    apply norm_integral_le_of_norm_le hm
    exact Filter.Eventually.of_forall fun x => by
      rw [add_zero, ← smul_sub, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hd _ _ ht) (abs_nonneg _)
  rw [he, hv]
  have hi : IntervalIntegrable S volume 0 (1/h) := by
    have hm : StronglyMeasurable S := by
      exact (show StronglyMeasurable (fun w : ℝ × ℝ => w.2 • F (w.2+w.1)) from
        measurable_snd.stronglyMeasurable.smul
          (hF.comp_measurable (measurable_snd.add measurable_fst))).integral_prod_right
    apply (intervalIntegrable_const (c := firstMoment*K + ‖S 0‖)).mono_fun hm.aestronglyMeasurable
    apply (ae_restrict_iff' measurableSet_uIoc).mpr
    exact Filter.Eventually.of_forall fun t ht => by
      rw [Set.uIoc_of_le h0] at ht
      exact (norm_le_norm_sub_add (S t) (S 0)).trans
        ((add_le_add_left (hb t (Set.Ioc_subset_Icc_self ht)) _).trans (Real.le_norm_self _))
  rw [← intervalIntegral.integral_sub hi intervalIntegrable_const]
  simpa [abs_of_pos hh, mul_comm] using
    intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => S t - S 0) (a := (0:ℝ)) (b := 1/h)
      (fun t ht => hb t (by rw [Set.uIoc_of_le h0] at ht; exact Set.Ioc_subset_Icc_self ht))

end SharpMetricCotype
