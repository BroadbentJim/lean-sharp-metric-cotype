import SharpMetricCotype.Gaussian.List
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
noncomputable section
open Finset Real MeasureTheory
open scoped BigOperators Topology
namespace SharpMetricCotype.Gaussian
open Endpoint
variable {I : Type} [Fintype I] {J : Type} [Fintype J] {τ L r s t δ η n : ℝ}


namespace Powers
variable {X : Type} [Fintype X] {x y d : ℝ} {f g : X → ℝ}

/-- Both the numerator and the dimension estimate follow from this
one tangent bound. For the latter take y = exp (-2). -/
lemma tangent (hL : 1 < L) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^L-y^L ≤ L*x^(L-1)*(x-y) := by
  rcases hx.eq_or_lt with rfl|hp
  · rw [Real.zero_rpow (by linarith : L ≠ 0),Real.zero_rpow (by linarith : L-1 ≠ 0)]
    linarith [Real.rpow_nonneg hy L]
  have h := one_add_mul_self_le_rpow_one_add (s := y/x-1)
    (by linarith [div_nonneg hy hp.le]) hL.le
  rw [add_sub_cancel,Real.div_rpow hy hp.le,le_div_iff₀ (by positivity)] at h
  rw [Real.rpow_sub_one hp.ne']
  field_simp at h ⊢
  linarith

def mass (L : ℝ) (f : X → ℝ) := ∑ i, f i ^ L
def den (L : ℝ) (f : X → ℝ) := max 1 (mass L f)
def wt (L : ℝ) (f : X → ℝ) (i : X) := (f i)^L/den L f

lemma dp (L : ℝ) (f : X → ℝ) : 0 < den L f := lt_max_of_lt_left one_pos

lemma slopes (hL : 1 < L) (hc : (Fintype.card X:ℝ) ≤ exp (2*L)) (hf : ∀ i, 0 ≤ f i) :
    ∑ i, L*(f i)^(L-1) ≤ exp 2*L*den L f := by
  have hh (i : X) :
      L*(f i)^(L-1)*exp (-2) ≤ exp (-(2*L))+(L-1)*(f i)^L := by
    have ht := tangent hL (hf i) (exp_pos (-2)).le
    have he : (f i)^(L-1)*(f i) = (f i)^L := by
      rw [← Real.rpow_add_one' (hf i) (by linarith : L-1+1 ≠ 0),sub_add_cancel]
    rw [show -(2*L) = (-2)*L by ring,Real.exp_mul]
    linarith [congrArg (fun a => L*a) he]
  have h := sum_le_sum (s := univ) (fun i _ => hh i)
  rw [← sum_mul,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum _ _ (L-1)] at h
  have hr : (Fintype.card X:ℝ)*exp (-(2*L)) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)];exact hc
  apply le_of_mul_le_mul_right _ (exp_pos (-2))
  rw [show exp 2*L*den L f*exp (-2) = L*den L f by rw [exp_neg];field_simp]
  have hm : mass L f ≤ den L f := le_max_right _ _
  have hd : 1 ≤ den L f := le_max_left _ _
  unfold mass at hm
  linarith only [h,hr,mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hL.le),hd]

lemma total (L : ℝ) (f : X → ℝ) : ∑ i, wt L f i = mass L f/den L f := by
  simp [wt,mass,sum_div]

lemma total_le (L : ℝ) (f : X → ℝ) : ∑ i, wt L f i ≤ 1 := by
  rw [total,div_le_one (dp L f)];exact le_max_right _ _

lemma total_eq (L : ℝ) (hf : ∀ i, 0 ≤ f i) {i : X} (hi : f i = 1) :
    ∑ j, wt L f j = 1 := by
  have hm : 1 ≤ mass L f := by
    refine le_trans ?_ (single_le_sum (f := fun j => (f j)^L)
      (fun j _ => Real.rpow_nonneg (hf j) _) (mem_univ i))
    rw [hi,Real.one_rpow]
  rw [total,div_eq_iff (dp L f).ne',one_mul,den,max_eq_right hm]

lemma compare (h : mass L g ≤ mass L f) : ∑ i, wt L g i ≤ ∑ i, wt L f i := by
  by_cases h₁ : 1 ≤ mass L f
  · refine (total_le _ _).trans_eq ?_
    rw [total,eq_div_iff (dp L f).ne',one_mul,den,max_eq_right h₁]
  have h₂ : mass L g ≤ 1 := by linarith
  simp only [total,den,max_eq_left h₂,max_eq_left (le_of_not_ge h₁),div_one]
  exact h

lemma directed (hL : 1 < L) (hc : (Fintype.card X:ℝ) ≤ exp (2*L))
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (h : mass L g ≤ mass L f)
    (hd : 0 ≤ d) (hv : ∀ i, |f i-g i| ≤ d) :
    ∑ i, |wt L f i-wt L g i| ≤ 2*exp 2*L*d := by
  have hp := dp L f
  have hl : 0 < L := by linarith
  have hm : den L g ≤ den L f := max_le_max le_rfl h
  have H (i : X) : |wt L f i-wt L g i| ≤
      2*(L*(f i)^(L-1)*d/den L f)-(wt L f i-wt L g i) := by
    have hn := hf i
    have hb : wt L f i-wt L g i ≤ L*(f i)^(L-1)*d/den L f := by
      unfold wt
      refine (sub_le_sub_left (div_le_div_of_nonneg_left
        (Real.rpow_nonneg (hg i) L) (dp L g) hm) _).trans ?_
      rw [← sub_div]
      exact div_le_div_of_nonneg_right ((tangent hL hn (hg i)).trans
        (mul_le_mul_of_nonneg_left (abs_le.mp (hv i)).2 (by positivity))) hp.le
    rw [abs_le]
    constructor <;> linarith [show 0 ≤ L*(f i)^(L-1)*d/den L f by positivity]
  refine (sum_le_sum (s := univ) (fun i _ => H i)).trans ?_
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← sum_div,← sum_mul]
  refine (sub_le_self _ (sub_nonneg.mpr (compare h))).trans ?_
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (slopes hL hc hf) hd) hp.le) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  field_simp

lemma variation (hL : 1 < L) (hc : (Fintype.card X:ℝ) ≤ exp (2*L))
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hd : 0 ≤ d) (hv : ∀ i, |f i-g i| ≤ d) :
    ∑ i, |wt L f i-wt L g i| ≤ 2*exp 2*L*d := by
  rcases le_total (mass L g) (mass L f) with h|h
  · exact directed hL hc hf hg h hd hv
  simpa only [abs_sub_comm] using directed hL hc hg hf h hd
    (fun i => by rw [abs_sub_comm];exact hv i)
end Powers

end SharpMetricCotype.Gaussian
