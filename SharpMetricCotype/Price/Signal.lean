import SharpMetricCotype.Price.Agenda
import SharpMetricCotype.Price.Walk

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Book Endpoint Lower MeasureTheory Noise Gaussian
open Endpoint.Square Book.Schedule
namespace Agenda
variable {n b K : ℕ} [NeZero (4*b)] (S : Agenda n b K)

open ProbabilityTheory
variable {I : Type}

def probe (i : I) (a : ℝ) (z : I → ℝ) := shiftedClip (z i - a)

lemma probe_bound (i : I) (a : ℝ) (z : I → ℝ) : |probe i a z| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma probe_meas (i : I) (a : ℝ) : Measurable (probe i a) := by
  unfold probe shiftedClip
  fun_prop

lemma probe_lip (i : I) (a : ℝ) : leaf.Lip 1 (probe i a) := by
  change ∀ z w : I → ℝ, ∀ d : ℝ, 0 ≤ d → (∀ j, |w j - z j| ≤ d) → |probe i a z - probe i a w| ≤ 1*d
  intro z w d hd h
  have h' : |w i - z i| ≤ d := h i
  rw [one_mul]
  unfold probe shiftedClip
  simp only [max_def,min_def]
  split_ifs <;> exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp h').1,(abs_le.mp h').2])

variable [Fintype I]
lemma marginal (i : I) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ z : I → ℝ, f (z i) ∂Measure.pi fun _ => normal 1) =
    ∫ z, f z ∂gaussianReal 0 1 := by
  have hn : normal 1 = gaussianReal 0 1 := by
    unfold normal
    congr 1
    ext
    simp
    rfl
  have h := measurePreserving_eval (fun _ => normal 1) i
  have h' := integral_map (μ:=Measure.pi fun _ : I => normal 1) h.measurable.aemeasurable hf.aestronglyMeasurable
  rw [h.map_eq] at h'
  exact h'.symm.trans (congrArg (fun ν => ∫ z, f z ∂ν) hn)

lemma probe_mean (i : I) (a : ℝ) (t : I → ℝ) :
    leaf.mean t (probe i a) =
      ∫ z, shiftedClip (z+t i-a) ∂gaussianReal 0 1 := by
  refine (Channel.mean_eq (R:=leaf) (probe_meas i a) (probe_bound i a) t).trans ?_
  exact marginal i (fun z => shiftedClip (z+t i-a)) (by unfold shiftedClip; fun_prop)

lemma probe_neg (i : I) (a : ℝ) (t : I → ℝ) (he : a - t i = 1) :
    leaf.mean t (probe i a) ≤ 0 := by
  have h (z : ℝ) : shiftedClip (z+t i-a) = -shiftedClip (-z) := by
    unfold shiftedClip
    simp only [max_def,min_def]
    split_ifs <;> linarith
  rw [probe_mean]
  simp_rw [h,integral_neg]
  have hneg : (gaussianReal 0 1).map (fun z : ℝ => -z) = gaussianReal 0 1 := by
    simp [gaussianReal_map_neg]
  have hm : Measurable shiftedClip := by unfold shiftedClip; fun_prop
  rw [← integral_map (by fun_prop : AEMeasurable (fun z : ℝ => -z) (gaussianReal 0 1))
      hm.aestronglyMeasurable,hneg]
  linarith [clip_signal]
end Agenda

end SharpMetricCotype.Price
