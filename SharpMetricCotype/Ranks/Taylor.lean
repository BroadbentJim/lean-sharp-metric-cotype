import SharpMetricCotype.Ranks.Gradient
import Mathlib.Analysis.Calculus.MeanValue
noncomputable section
open Finset MeasureTheory Real
open scoped BigOperators Topology
namespace SharpMetricCotype.Ranks

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {ρ T : ℝ}

variable (hk : k+1 ≤ Fintype.card I) {x y : I → ℝ}

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Laplace μ ρ)

def thermal (hk : k+1 ≤ Fintype.card I) (μ : Measure ℝ) (T : ℝ) (x : I → ℝ) :=
  ∫ z, top hk T (x+z) ∂joint I μ

def sectionVal (hk : k+1 ≤ Fintype.card I) (μ : Measure ℝ) (T : ℝ) (i : I) (x z : I → ℝ) :=
  ∫ u, top hk T (x+Function.update z i u) ∂μ

lemma top_int (μ : Measure ℝ) [IsProbabilityMeasure μ] (hT : 0 ≤ T) (x : I → ℝ) :
    Integrable (fun z => top hk T (x+z)) (joint I μ) := by
  have := top_cont hk T
  exact bounded _ (Continuous.measurable (by fun_prop)) (a := ((k+1:ℕ):ℝ)*T)
    fun _ => by rw [abs_of_nonneg (top_bounds hk hT _).1];exact (top_bounds hk hT _).2

lemma section_int (μ : Measure ℝ) [IsProbabilityMeasure μ] (hT : 0 ≤ T) (i : I) (x : I → ℝ) :
    Integrable (sectionVal hk μ T i x) (joint I μ) := by
  have h : Integrable (fun z => top hk T (x+z)) (((joint I μ).prod μ).map (reset i)) := by
    rw [reset_law]
    exact top_int hk μ hT _
  exact (h.comp_measurable (measurable_reset i)).integral_prod_left

lemma integrate_section (μ : Measure ℝ) [IsProbabilityMeasure μ] (hT : 0 ≤ T) (i : I) (x : I → ℝ) :
    thermal hk μ T x = ∫ z, sectionVal hk μ T i x z ∂joint I μ :=
  resample μ i _ (top_int hk μ hT _)

include hμ
lemma section_eq (T : ℝ) (i : I) (h : ∀ j, j ≠ i → y j = x j) (z : I → ℝ) :
    let a := cut hk i (x+z)
    let b := max T a
    sectionVal hk μ T i y z = (min T a +
      ∑ j ∈ chosen hk i (fun l => |(x+z) l|), min T |(x+z) j|) + value ρ a b (y i) := by
  intro a b
  let A := ∑ j ∈ chosen hk i (fun l => |(x+z) l|), min T |(x+z) j|
  have he (u : ℝ) :
      top hk T (y+Function.update z i u) = (min T a+A) +
        (excess a (b-a) (y i+u) + excess a (b-a) (-(y i+u))) := by
    rw [top_swap hk (x := x+z) i (by intro j hj;simp [hj,h j hj]),
      Pi.add_apply,Function.update_self,split_excess (cut_nn hk i _)]
    dsimp only [a,b,A];ring
  unfold sectionVal
  simp_rw [he]
  have hba : a ≤ b := le_max_right _ _
  rw [integral_add (integrable_const _),integral_const,probReal_univ,one_smul,
    value_integral hμ hba]
  refine (show Integrable (fun u => excess a (b-a) (y i+u)) μ from ?_).add
    (show Integrable (fun u => excess a (b-a) (-(y i+u))) μ from ?_)
  all_goals
    refine bounded μ (a := b-a) (by unfold excess;fun_prop) ?_
    intro u; rw [abs_of_nonneg (excess_bounds (sub_nonneg.mpr hba) _).1]
    exact (excess_bounds (sub_nonneg.mpr hba) _).2

lemma coordinate_min (hT : 0 ≤ T) (i : I) (h : ∀ j, j ≠ i → y j = x j) (hx : x i = 0) :
    thermal hk μ T x ≤ thermal hk μ T y := by
  rw [integrate_section hk μ hT i x,integrate_section hk μ hT i y]
  apply integral_mono (section_int hk μ hT i x) (section_int hk μ hT i y)
  intro z
  rw [section_eq hk hμ T i (x := x) (fun _ _ => rfl),section_eq hk hμ T i h,hx]
  exact add_le_add le_rfl (value_min hμ.pos (cut_nn hk i _) (le_max_right _ _) _)

lemma coordinate_error (hT : 0 ≤ T) (i : I) (h : ∀ j, j ≠ i → y j = x j) (o : I → ℝ)
    {d : ℝ} (hd : 2*d/ρ ≤ 1) (hx : ∀ j, |x j-o j| ≤ d) (hy : ∀ j, |y j-o j| ≤ d) :
    |thermal hk μ T y - thermal hk μ T x - score hk μ ρ T o i * (y i-x i)| ≤
      8*d/ρ * |y i-x i| := by
  rw [integrate_section hk μ hT i x,integrate_section hk μ hT i y,score,
    ← integral_mul_const,← integral_sub (section_int hk μ hT i y) (section_int hk μ hT i x),
    ← integral_sub (show Integrable (fun z => sectionVal hk μ T i y z -
       sectionVal hk μ T i x z) (joint I μ) from (section_int hk μ hT i y).sub (section_int hk μ hT i x))
      ((score_integrable hk hμ o i T).mul_const _),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (le_trans
    (integral_mono (((section_int hk μ hT i y).sub (section_int hk μ hT i x)).sub
      ((score_integrable hk hμ o i T).mul_const _)).norm
      (integrable_const (8*d/ρ * |y i-x i|)) ?_) (by simp))
  intro z
  dsimp only [Pi.sub_apply]
  rw [section_eq hk hμ T i h,section_eq hk hμ T i (x := x) (fun _ _ => rfl),
    add_sub_add_left_eq_sub]
  let a := cut hk i (x+z)
  let b := max T a
  let c := cut hk i (o+z)
  let G := change ρ c (max T c) (o i)
  have hd0 := (abs_nonneg _).trans (hx i)
  have hc : |a-c| ≤ d :=
    cut_change hk i hd0 fun j _ => by simpa using hx j
  let f := fun u => value ρ a b u - G*(u-x i)
  let f' := fun u => change ρ a b u - G
  let U := Set.Icc (o i-d) (o i+d)
  have he (u : ℝ) (_ : u ∈ U) : HasDerivWithinAt f (f' u) U u := by
    apply HasDerivAt.hasDerivWithinAt
    simpa [f,f'] using! (value_deriv ρ a b u).sub
      (((hasDerivAt_id' u).sub_const (x i)).const_mul G)
  have hg (u : ℝ) (hu : u ∈ U) : ‖f' u‖ ≤ 8*d/ρ := by
    rw [Real.norm_eq_abs]
    have hp := hμ.pos
    exact (change_move hp hd hc (max_move hc T) (show |u-o i| ≤ d by
      rw [abs_le];constructor <;> linarith [hu.1,hu.2]) (le_max_right _ _)).trans
      (mul_le_of_le_one_right (by positivity) (award_bounds hμ (cut_nn hk i _) _).2)
  have hx' : x i ∈ U := by constructor <;> linarith [abs_le.mp (hx i)]
  have hy' : y i ∈ U := by constructor <;> linarith [abs_le.mp (hy i)]
  have H := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le he hg hx' hy'
  rw [show f (y i) - f (x i) = value ρ a b (y i)-value ρ a b (x i)-G*(y i-x i) by
    unfold f;ring,Real.norm_eq_abs (y i-x i)] at H
  exact H

end SharpMetricCotype.Ranks
