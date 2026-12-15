import SharpMetricCotype.Gaussian.Compact
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
noncomputable section
open Finset Real MeasureTheory
open scoped BigOperators Topology
namespace SharpMetricCotype.Gaussian

variable {I : Type} [Fintype I] {J : Type} [Fintype J] {X : Type} [MeasurableSpace X]

/-- A finite probability table with the prescribed column sums, preserving
every closed homogeneous relation between the likelihoods. -/
theorem cubature [Nonempty I] {μ : Measure X} (f : X → I → ℝ)
    (hm : ∀ i, Measurable fun y => f y i) (hp : ∀ y i, 0 < f y i)
    (hi : ∀ i, Integrable (fun y => f y i) μ) (he : ∀ i, (∫ y, f y i ∂μ) = 1) :
    ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → I → ℝ), (∀ i, ∑ w, p w i = 1) ∧
      ∀ w, p w ∈ closure {z | ∃ (y : X) (t : ℝ), 0 ≤ t ∧ z = t • f y} := by
  classical
  let N : ℝ := Fintype.card I
  let total := fun y => ∑ i, f y i
  let a := fun y => total y / N
  let F := fun y i => f y i / total y
  have hn : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos (α := I)
  have ht (y) : 0 < total y := sum_pos (fun i _ => hp y i) univ_nonempty
  have ha : Measurable a := (Finset.measurable_sum _ fun i _ => hm i).div_const _
  have hai : Integrable a μ := (integrable_finsetSum _ (fun i _ => hi i)).div_const _
  have hae : (∫ y, a y ∂μ) = 1 := by
    unfold a total
    rw [integral_div,integral_finsetSum _ (fun i _ => hi i)]
    simp only [he,sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact div_self hn.ne'
  have hap (y) : 0 ≤ a y := (div_pos (ht _) hn).le
  let ν := μ.withDensity fun y => ENNReal.ofReal (a y)
  have : IsProbabilityMeasure ν := by
    constructor
    unfold ν
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hai (Filter.Eventually.of_forall hap),hae]
    simp
  have hf : Measurable F :=
    Measurable.of_eval fun i => (hm i).div (Finset.measurable_sum _ fun j _ => hm j)
  have hb (y) : F y ∈ Set.Icc (0 : I → ℝ) 1 := by
    exact ⟨fun i => (div_pos (hp y i) (ht y)).le,fun i =>
      (div_le_one (ht y)).mpr (single_le_sum (f := f y) (fun j _ => (hp y j).le) (mem_univ i))⟩
  have hfi : Integrable F ν := by
    apply Integrable.of_bound hf.aestronglyMeasurable 1
    refine Filter.Eventually.of_forall fun y => (pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_
    intro i
    rw [Real.norm_eq_abs,abs_of_nonneg ((hb y).1 i)]
    exact (hb y).2 i
  let K := closure (Set.range F)
  have hk : IsCompact K := isCompact_Icc.of_isClosed_subset isClosed_closure
    (closure_minimal (Set.range_subset_iff.mpr hb) isClosed_Icc)
  have hm' := (convex_convexHull ℝ K).integral_mem (hull_compact hk).isClosed
    (Filter.Eventually.of_forall fun y => subset_convexHull ℝ K
      (subset_closure (Set.mem_range_self y))) hfi
  obtain ⟨Ω,hΩ,w,z,hw,_,hz,hs⟩ := mem_convexHull_iff_exists_fintype.mp hm'
  refine ⟨Ω,hΩ,fun i j => (N*w i)*z i j,?_,?_⟩
  · intro i
    let e : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hsum : (∑ j, w j * z j i) = ∫ y, F y i ∂ν := by
      have h := (congrArg e hs).trans (e.integral_comp_comm hfi).symm
      simp only [map_sum,map_smul,smul_eq_mul] at h
      exact h
    simp_rw [mul_assoc N,← mul_sum,hsum]
    unfold ν
    rw [integral_withDensity_eq_integral_toReal_smul ha.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have ht' (y) : a y * F y i = f y i / N := by
      have := ht y
      unfold a F
      field_simp
    simp only [ENNReal.toReal_ofReal (hap _),smul_eq_mul,ht']
    rw [integral_div,he];field_simp
  intro i
  let A := {z | ∃ (y : X) (t : ℝ), 0 ≤ t ∧ z = t • f y}
  have hc : Continuous (fun u : I → ℝ => (N*w i) • u) := by fun_prop
  refine (closure_minimal (t := (fun u : I → ℝ => (N*w i) • u) ⁻¹' closure A) ?_
    (isClosed_closure.preimage hc)) (hz i)
  rintro _ ⟨y,rfl⟩
  refine subset_closure ⟨y,N*w i/total y,div_nonneg (mul_nonneg hn.le (hw i)) (ht y).le,?_⟩
  ext j
  simp only [Pi.smul_apply,smul_eq_mul,F]
  ring

end SharpMetricCotype.Gaussian
