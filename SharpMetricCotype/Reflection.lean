module

public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Gaussian directional estimate. The target can itself be an Lq space of
functions of a base point and independent block signs. -/
noncomputable section
namespace SharpMetricCotype
open MeasureTheory ProbabilityTheory Submodule
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def mirror (u : E) : E ≃ₗᵢ[ℝ] E := (ℝ ∙ u)ᗮ.reflection

theorem mirror_eq {u : E} (hu : ‖u‖ = 1) (z : E) :
    mirror u z = z - (2 * ⟪u,z⟫) • u := by
  rw [mirror, reflection_orthogonal_apply, reflection_singleton_apply, hu]
  simp [two_smul, two_mul, add_smul]

theorem mirror_inner {u : E} (hu : ‖u‖ = 1) (z : E) : ⟪u,mirror u z⟫ = -⟪u,z⟫ := by
  rw [mirror_eq hu, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem inner_sq {u : E} (hu : ‖u‖ = 1) :
    (∫ z, ⟪u,z⟫ ^ 2 ∂stdGaussian E) = 1 := by
  let L := InnerProductSpace.toDual ℝ E u
  have hv := variance_dual_stdGaussian L
  rw [variance_eq_integral L.continuous.aemeasurable, integral_strongDual_stdGaussian] at hv
  simpa [L, hu] using hv

/-- Only differences across the reflecting hyperplane enter this estimate.
The scale r in the application is the width divided by the square root of
the group size. -/
theorem score_bound (u : E) (hu : ‖u‖ = 1) (F : E → Y) {K r : ℝ}
    (hK : 0 ≤ K) (hr : 1 ≤ r)
    (hint : Integrable (fun z => ⟪u,z⟫ • F z) (stdGaussian E))
    (hd : ∀ z, ‖F z - F (mirror u z)‖ ≤ K * (1 + r * |⟪u,z⟫|)) :
    ‖∫ z, ⟪u,z⟫ • F z ∂stdGaussian E‖ ≤ 2 * K * r := by
  let μ := stdGaussian E
  let g := fun z => ⟪u,z⟫ • F z
  have hp : MeasurePreserving (mirror u) μ μ :=
    ⟨(mirror u).continuous.measurable, stdGaussian_map _⟩
  have hi : (∫ z, g (mirror u z) ∂μ) = ∫ z, g z ∂μ := by
    have hm : AEStronglyMeasurable g (μ.map (mirror u)) := by
      rw [hp.map_eq]
      exact hint.aestronglyMeasurable
    rw [← integral_map hp.measurable.aemeasurable hm, hp.map_eq]
  have hs : Integrable (fun z => ⟪u,z⟫^2) μ :=
    (IsGaussian.memLp_two_id.continuousLinearMap_comp (innerSL ℝ u)).integrable_sq
  have ht : Integrable (fun z => 2*K*r * (1 + ⟪u,z⟫^2)) μ :=
    ((integrable_const (1:ℝ)).add hs).const_mul _
  have he (z : E) : ‖g z + g (mirror u z)‖ ≤ 2*K*r * (1 + ⟪u,z⟫^2) := by
    unfold g
    rw [mirror_inner hu, neg_smul, ← sub_eq_add_neg, ← smul_sub, norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (hd z) (abs_nonneg _)).trans ?_
    have hr0 : 0 ≤ r := by linarith
    have ha : |⟪u,z⟫| ≤ r * (1 + ⟪u,z⟫^2) := by
      have hh : |⟪u,z⟫| ≤ 1 + ⟪u,z⟫^2 := by
        nlinarith [sq_nonneg (|⟪u,z⟫| - 1), sq_abs ⟪u,z⟫]
      exact hh.trans (le_mul_of_one_le_left (by positivity) hr)
    have hb := mul_le_mul_of_nonneg_left ha hK
    have hx := congrArg (fun a => K*r*a) (sq_abs ⟪u,z⟫)
    linarith only [hb, hx, mul_nonneg hK hr0]
  have hb := norm_integral_le_of_norm_le ht (Filter.Eventually.of_forall he)
  have hg : Integrable g μ := hint
  have hg' : Integrable (fun z => g (mirror u z)) μ :=
    hp.integrable_comp_of_integrable hg
  rw [integral_add hg hg', hi, ← two_smul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    integral_const_mul, integral_add (integrable_const _) hs, integral_const, probReal_univ,
    one_smul, inner_sq hu] at hb
  change ‖∫ z, g z ∂μ‖ ≤ _
  linarith only [hb]

end SharpMetricCotype
