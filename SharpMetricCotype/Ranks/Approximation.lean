import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import SharpMetricCotype.Ranks.Taylor
noncomputable section
open Finset MeasureTheory Real
open scoped BigOperators Topology
namespace SharpMetricCotype.Ranks

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {ρ T : ℝ}

variable (hk : k+1 ≤ Fintype.card I) {x y : I → ℝ}

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Laplace μ ρ)

include hμ
lemma excess_mean (hT : 0 ≤ T) {a : ℝ} (ha : 0 ≤ a) :
    (∫ z, excess a T |z| ∂μ) ≤ ρ*Real.exp (-a/ρ) := by
  have hp := hμ.pos
  have h (r : ℝ) (hr : a-0 ≤ r) :
      μ.real {z | r < |z|} = Real.exp (-r/ρ) := by
    have h0 : 0 ≤ r := by linarith
    simpa [award,Q_right h0] using award_eq hμ h0 0
  have hv := tail_integral μ (fun z => |z|) (by fun_prop) a 0 hT (fun r => exp (-r/ρ)) h
  simp only [zero_add,sub_zero] at hv
  rw [hv]
  have hd (r : ℝ) : HasDerivAt (fun z => -ρ*exp (-z/ρ)) (exp (-r/ρ)) r := by
    have H := (((hasDerivAt_neg r).div_const ρ).exp).const_mul (-ρ)
    convert H using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  linarith [mul_pos hp (exp_pos (-(a+T)/ρ))]

lemma approx (hT : 0 ≤ T) (x : I → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    |thermal hk μ T x - top hk T x| ≤
      ((k+1:ℕ):ℝ)*a+(Fintype.card I:ℝ)*(ρ*Real.exp (-a/ρ)) := by
  let f (i : I) (z : I → ℝ) := excess a T |z i|
  have hf (i : I) : Integrable (f i) (joint I μ) := by
    refine bounded _ (a := T) (by unfold f excess;fun_prop) ?_
    intro z
    rw [abs_of_nonneg (excess_bounds hT _).1]
    exact (excess_bounds hT _).2
  let g (z : I → ℝ) := ((k+1:ℕ):ℝ)*a+∑ i, f i z
  have hg : Integrable g (joint I μ) :=
    (integrable_const _).add (integrable_finsetSum _ fun i _ => hf i)
  have h (z : I → ℝ) : |top hk T (x+z)-top hk T x| ≤ g z := by
    have h1 : top hk T (x+z)-top hk T x ≤ g z := by
      simpa [f,g] using top_compare hk hT (x+z) x ha
    have h2 : top hk T x-top hk T (x+z) ≤ g z := by
      simpa [f,g] using top_compare hk hT x (x+z) ha
    rw [abs_le];constructor <;> linarith
  have h0 : thermal hk μ T x - top hk T x = ∫ z, top hk T (x+z) - top hk T x ∂joint I μ := by
    rw [integral_sub (top_int hk μ hT _) (integrable_const _),integral_const,probReal_univ,
      one_smul];rfl
  rw [h0,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    ((top_int hk μ hT _).sub (integrable_const _)).norm hg
      (fun z => by simpa only [Real.norm_eq_abs,Pi.sub_apply] using h z)).trans ?_)
  unfold g
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => hf i),
    integral_const,probReal_univ,one_smul,integral_finsetSum _ (fun i _ => hf i)]
  apply add_le_add le_rfl
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => ?_
  exact (marginal μ i (fun z => excess a T |z|) (by unfold excess;fun_prop)).le.trans
    (excess_mean hμ hT ha)

end SharpMetricCotype.Ranks
