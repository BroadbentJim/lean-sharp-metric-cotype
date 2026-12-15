import SharpMetricCotype.Gaussian.Power
noncomputable section
open Finset Real MeasureTheory
open scoped BigOperators Topology
namespace SharpMetricCotype.Gaussian
open Endpoint
variable {I : Type} [Fintype I] {J : Type} [Fintype J] {τ L r s t δ η n : ℝ}

namespace Powers

variable {X Ω : Type} [Fintype X] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f g : Ω → X → ℝ}

lemma measurable_wt (L : ℝ) (hf : ∀ i, Measurable fun y => f y i) (i : X) :
    Measurable (fun y => wt L (f y) i) := by
  unfold wt den mass
  fun_prop

lemma integrable_wt (L : ℝ) (hf : ∀ i, Measurable fun y => f y i)
    (hp : ∀ y i, 0 ≤ f y i) (i : X) : Integrable (fun y => wt L (f y) i) μ := by
  refine Ranks.bounded μ (measurable_wt L hf i) (a := 1) fun y => ?_
  have hn (i) : 0 ≤ wt L (f y) i := div_nonneg (Real.rpow_nonneg (hp _ _) _) (dp _ _).le
  rw [abs_of_nonneg (hn i)]
  exact (single_le_sum (f := wt L (f y)) (fun j _ => hn j) (mem_univ i)).trans (total_le _ _)

lemma variation_int (L : ℝ) (hf : ∀ i, Measurable fun y => f y i)
    (hg : ∀ i, Measurable fun y => g y i) (fp : ∀ y i, 0 ≤ f y i)
    (gp : ∀ y i, 0 ≤ g y i) :
    Integrable (fun y => ∑ i, |wt L (f y) i - wt L (g y) i|) μ :=
  integrable_finsetSum _ fun i _ =>
    ((integrable_wt L hf fp i).sub (integrable_wt L hg gp i)).norm

lemma choice [Nonempty X] (hL : 65536 ≤ L) (hc : (Fintype.card X:ℝ) ≤ exp (2*L))
    (hf : ∀ i, Measurable fun y => f y i) (hg : ∀ i, Measurable fun y => g y i)
    (fp : ∀ y i, f y i ∈ Set.Icc (0:ℝ) 1) (gp : ∀ y i, g y i ∈ Set.Icc (0:ℝ) 1)
    (h : L^2*(∫ y, ⨆ i, |f y i-g y i| ∂μ) ≤ 12*t) :
    (∫ y, ∑ i, |wt L (f y) i - wt L (g y) i| ∂μ) ≤ t := by
  let d := fun y => ⨆ i, |f y i-g y i|
  have h1 (y i) : |f y i-g y i| ≤ d y := le_ciSup (f := fun j => |f y j-g y j|) (Set.finite_range _).bddAbove i
  have hd (y) : 0 ≤ d y := (abs_nonneg _).trans (h1 y (Classical.arbitrary X))
  have hi : Integrable d μ := by
    refine Ranks.bounded μ (Measurable.iSup fun i => ((hf i).sub (hg i)).norm)
      (a := 1) fun y => ?_
    rw [abs_of_nonneg (hd y)]
    exact ciSup_le fun i => abs_le.mpr
      ⟨by linarith [(fp y i).1,(gp y i).2],by linarith [(fp y i).2,(gp y i).1]⟩
  have hl : 1 < L := by linarith
  refine (integral_mono (variation_int L hf hg (fun y i => (fp y i).1)
    (fun y i => (gp y i).1)) (hi.const_mul (2*exp 2*L))
      (fun y => variation hl hc (fun i => (fp y i).1) (fun i => (gp y i).1)
        (hd y) (h1 y))).trans ?_
  rw [integral_const_mul]
  have he : exp 2 ≤ 9 := by
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith [exp_one_lt_three,exp_pos 1]
  have hm : 12*(2*exp 2*L) ≤ L^2 := by
    nlinarith [mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ L)]
  change L^2*(∫ y, d y ∂μ) ≤ 12*t at h
  linarith only [h,mul_le_mul_of_nonneg_right hm (integral_nonneg (μ := μ) hd)]
end Powers

end SharpMetricCotype.Gaussian
