import SharpMetricCotype.Ranks.Bound
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
noncomputable section
open Finset MeasureTheory Real
open scoped BigOperators Topology
namespace SharpMetricCotype.Ranks

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {ρ T : ℝ}

/-- The Laplace law, specified by its two one-sided survival functions. -/
def Q (ρ a : ℝ) := if a ≤ 0 then 1 - exp (a/ρ)/2 else exp (-a/ρ)/2
structure Laplace (μ : Measure ℝ) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  right : ∀ a, μ.real {z | a < z} = Q ρ a
  left : ∀ a, μ.real {z | a < -z} = Q ρ a

lemma Q_zero (ρ : ℝ) : Q ρ 0 = 1/2 := by norm_num [Q]
lemma Q_right {a : ℝ} (ha : 0 ≤ a) : Q ρ a = exp (-a/ρ)/2 := by
  rcases ha.eq_or_lt with rfl|h
  · simp [Q_zero]
  exact ite_eq_right h.not_ge
lemma Q_left {a : ℝ} (ha : a ≤ 0) : Q ρ a = 1-exp (a/ρ)/2 := ite_eq_left ha
lemma Q_cont (ρ : ℝ) : Continuous (Q ρ) := by
  unfold Q
  exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
    (by intro x h;change x = 0 at h;subst x;norm_num)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
abbrev joint (I : Type) [Fintype I] (μ : Measure ℝ) := Measure.pi (fun _ : I => μ)

def reset (i : I) (p : (I → ℝ) × ℝ) : I → ℝ := Function.update p.1 i p.2
omit [Fintype I] in
lemma measurable_reset (i : I) : Measurable (reset i) := by
  apply Measurable.of_eval
  intro j
  by_cases h : j = i
  · subst j;simp [reset,measurable_snd]
  simp [reset,h]
  fun_prop

lemma reset_law (μ : Measure ℝ) [IsProbabilityMeasure μ] (i : I) :
    ((joint I μ).prod μ).map (reset i) = joint I μ := by
  symm
  apply Measure.pi_eq
  intro s hs
  let t := Function.update s i Set.univ
  have he : reset i ⁻¹' Set.univ.pi s = (Set.univ.pi t) ×ˢ s i := by
    ext p
    simp only [Set.mem_preimage,Set.mem_univ_pi,Set.mem_prod,reset,t]
    constructor
    · intro h
      refine ⟨?_,by simpa using h i⟩
      intro j
      by_cases hji : j = i
      · subst j;simp
      simpa [hji] using h j
    rintro ⟨h,h'⟩ j
    by_cases hji : j = i
    · subst j;simpa
    simpa [hji] using h j
  rw [Measure.map_apply (measurable_reset _) (MeasurableSet.univ_pi hs),he,
    Measure.prod_prod,Measure.pi_pi]
  rw [← prod_erase_mul _ (fun j => μ (t j)) (mem_univ i),← prod_erase_mul _
    (fun j => μ (s j)) (mem_univ i)]
  simp only [t,Function.update_self,measure_univ,mul_one]
  congr 1
  exact prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]

lemma resample (μ : Measure ℝ) [IsProbabilityMeasure μ] (i : I) (f : (I → ℝ) → ℝ)
    (hf : Integrable f (joint I μ)) :
    (∫ z, f z ∂joint I μ) =
    ∫ z, ∫ y, f (Function.update z i y) ∂μ ∂joint I μ := by
  have hm : Integrable f (((joint I μ).prod μ).map (reset i)) := by rwa [reset_law]
  have he := integral_map (measurable_reset i).aemeasurable hm.aestronglyMeasurable
  rw [reset_law] at he
  exact he.trans (integral_prod _ (hm.comp_measurable (measurable_reset i)))

lemma bounded {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    {f : Ω → ℝ} (hm : Measurable f) {a : ℝ} (h : ∀ z, |f z| ≤ a) : Integrable f ν := by
  exact (integrable_const a).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by simpa using h z)

lemma marginal (μ : Measure ℝ) [IsProbabilityMeasure μ] (i : I) (f : ℝ → ℝ)
    (hm : Measurable f) : (∫ z, f (z i) ∂joint I μ) = ∫ t, f t ∂μ := by
  have h := integral_map (μ := joint I μ) (φ := Function.eval i)
    (measurable_pi_apply i).aemeasurable hm.aestronglyMeasurable
  simp [joint,Measure.pi_map_eval,Function.eval] at h
  exact h.symm

end SharpMetricCotype.Ranks
