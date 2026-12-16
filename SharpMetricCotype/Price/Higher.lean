import SharpMetricCotype.Endpoint.ProfileLift
import SharpMetricCotype.Gaussian.Statement

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Endpoint

/-- The existing all-scale integral gives precisely the auxiliary term.
    No dilation of H and no extra tail estimate are needed. -/
theorem integratedLift {S : Type} [Fintype S] {P H E : Profile S}
    {q A b s : ℝ} {k : ℕ} {t : Fin k → ℝ}
    (ha : 0 < 1-2/q) (hA : 0 ≤ A) (hb : 0 ≤ b) (hs : 0 < s)
    (ht : ∀ i, 0 ≤ t i) (hts : ∑ i, t i ^ 2 = 1) (μ : Fin k → S → ℝ)
    (h : ∀ u, 0 < u → Profile.Lift P H E A b s u) :
    weighted q t μ (P.level (1-2/q)) ≤ A * signed μ (H.level (1-2/q)) +
      b * (s^(1-2/q) * weighted q t μ (E.level (1-2/q))) := by
  have hi := P.integrate (H := H) (E := E) (b := b) (c := 0) (A := A)
    ha hs zero_lt_one ht μ
  simp only [zero_mul,add_zero] at hi
  exact hi fun u hu => Profile.one hA hb ht hts μ (h u hu)

open MeasureTheory ProbabilityTheory

def shiftedClip (z : ℝ) := max (-1:ℝ) (min 1 (1/2+z))

lemma clip_pair (z : ℝ) :
    1 - z^2 / 2 ≤ shiftedClip z + shiftedClip (-z) := by
  unfold shiftedClip
  simp only [max_def,min_def]
  split_ifs <;> nlinarith [sq_nonneg (z-1),sq_nonneg (z+1)]

/-- A stronger half-turn estimate using only symmetry and the second moment. -/
theorem clip_signal :
    1/4 ≤ ∫ z, shiftedClip z ∂gaussianReal 0 1 := by
  let μ := gaussianReal 0 1
  have hm : Measurable shiftedClip := by unfold shiftedClip; fun_prop
  have hi : Integrable shiftedClip μ := Ranks.bounded μ hm (a := 1) (by
    intro x
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)
  have hneg : μ.map (fun z : ℝ => -z) = μ := by
    simp [μ, gaussianReal_map_neg]
  have he : (∫ z, shiftedClip (-z) ∂μ) = ∫ z, shiftedClip z ∂μ := by
    rw [← integral_map (by fun_prop : AEMeasurable (fun z : ℝ => -z) μ)
      hm.aestronglyMeasurable,hneg]
  have hi' : Integrable (fun z => shiftedClip (-z)) μ := by
    exact (show MeasurePreserving (fun z : ℝ => -z) μ μ from
      ⟨by fun_prop,hneg⟩).integrable_comp_of_integrable hi
  have h2 : (∫ z, z^2 ∂μ) = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simpa [μ] using h
  have hs : Integrable (fun z : ℝ => z^2) μ := by
    by_contra hn
    rw [integral_undef hn] at h2
    norm_num at h2
  have h := integral_mono ((integrable_const (μ := μ) (1:ℝ)).sub (hs.div_const 2))
      (hi.add hi') clip_pair
  simp only [Pi.sub_apply,Pi.add_apply] at h
  rw [integral_sub (integrable_const _) (hs.div_const 2),integral_div,h2,
    integral_const,probReal_univ,one_smul,integral_add hi hi',he] at h
  change 1/4 ≤ ∫ z, shiftedClip z ∂μ
  linarith

/-- Select a different child in every coordinate. The inner law is arbitrary. -/
theorem selectLaw {I Z : Type} [Fintype I] [MeasurableSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν] (c : I → Bool) :
    MeasurePreserving (fun z : I → Bool → Z => fun i => z i (c i))
      (Measure.pi fun _ : I => Measure.pi fun _ : Bool => ν) (Measure.pi fun _ : I => ν) :=
  measurePreserving_pi (f := fun i => Function.eval (c i)) _ _
    (fun i => measurePreserving_eval (fun _ : Bool => ν) (c i))

end SharpMetricCotype.Price
