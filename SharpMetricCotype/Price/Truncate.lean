import SharpMetricCotype.Price.Bundle

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Filter Topology NormedSpace
open scoped ENNReal
namespace SumSpace
variable {I : Type} [DecidableEq I] {E : I → Type} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] {p : ℝ≥0∞} [Fact (1 ≤ p)]

def cut (s : Finset I) : lp E p →L[ℝ] lp E p :=
  ∑ i ∈ s, (lp.singleContinuousLinearMap ℝ E p i).comp (lp.evalCLM ℝ E p i)

lemma cut_apply (s : Finset I) (x : lp E p) :
    cut s x = ∑ i ∈ s, lp.single p i (x i) := by
  rw [cut,sum_apply]
  rfl

lemma cut_at (s : Finset I) (x : lp E p) (i : I) :
    cut s x i = if i ∈ s then x i else 0 := by
  rw [cut_apply,lp.coeFn_sum,Finset.sum_apply]
  by_cases hi : i ∈ s
  · rw [sum_eq_single_of_mem i hi]
    · simp [hi]
    · intro j _ hj; exact lp.single_apply_ne _ _ _ (Ne.symm hj)
  · rw [ite_eq_right hi]
    exact sum_eq_zero fun j hj => lp.single_apply_ne _ _ _ (by rintro rfl; contradiction)

lemma cut_norm (hp : 0 < p.toReal) (s : Finset I) (x : lp E p) : ‖cut s x‖ ≤ ‖x‖ := by
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp).mp
  rw [cut_apply,lp.norm_sum_single hp]
  exact lp.sum_rpow_le_norm_rpow hp x s

theorem strong (hp : 0 < p.toReal) (x : lp E p) :
    Tendsto (fun s : Finset I => cut s x) atTop (𝓝 x) := by
  simp_rw [cut_apply]
  exact lp.hasSum_single (by intro h; rw [h] at hp; simp at hp) x

lemma disjoint (hp : 2 ≤ p.toReal) (s : Finset I) (x y : lp E p)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    ‖cut s x + t • (y - cut s y)‖ ≤ 1+t^2 := by
  have hp' : 0 < p.toReal := by linarith
  apply lp.norm_le_of_forall_sum_le hp' (by positivity)
  intro u
  have h (i : I) : ‖(cut s x + t • (y - cut s y)) i‖ ^ p.toReal ≤
      ‖x i‖ ^ p.toReal + ‖(t • y) i‖ ^ p.toReal := by
    change ‖cut s x i + t • (y i - cut s y i)‖ ^ p.toReal ≤
      ‖x i‖ ^ p.toReal + ‖t • y i‖ ^ p.toReal
    by_cases hi : i ∈ s <;> simp [cut_at,hi] <;> positivity
  refine (sum_le_sum (s:=u) (fun i _ => h i)).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add (lp.sum_rpow_le_norm_rpow hp' x u)
    (lp.sum_rpow_le_norm_rpow hp' (t • y) u)).trans ?_
  rw [norm_smul,Real.norm_of_nonneg ht.le]
  have hc : t*‖y‖ ≤ t := mul_le_of_le_one_right ht.le hy
  refine le_trans (add_le_add (Real.rpow_le_one (norm_nonneg _) hx hp'.le)
    ((Real.rpow_le_rpow (by positivity) hc hp'.le).trans
      (Real.rpow_le_rpow_of_exponent_ge ht ht' hp))) ?_
  rw [Real.rpow_two]
  exact Real.self_le_rpow_of_one_le (by nlinarith) (by linarith)


theorem dual_strong (hp : 2 ≤ p.toReal) (f : StrongDual ℝ (lp E p)) :
    Tendsto (fun s : Finset I => f.comp (cut s)) atTop (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let t := min 1 (ε/(4*(‖f‖+1)))
  have ht : 0 < t := by unfold t; positivity
  have h1 : t ≤ 1 := min_le_left _ _
  have hf : t*‖f‖ ≤ ε/4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*(‖f‖+1))).mp
      (show t ≤ ε/(4*(‖f‖+1)) from min_le_right _ _)
    linarith
  obtain ⟨x,hx,hv⟩ := f.exists_lt_apply_of_lt_opNorm
    (show ‖f‖ - t*ε/4 < ‖f‖ by linarith [mul_pos ht hε])
  obtain ⟨x,hx,hv⟩ : ∃ x, ‖x‖ < 1 ∧ ‖f‖ - t*ε/4 < f x := by
    rw [Real.norm_eq_abs] at hv
    rcases lt_abs.mp hv with h|h
    · exact ⟨x,hx,h⟩
    · exact ⟨-x,by rwa [norm_neg],by rw [map_neg]; linarith⟩
  have hlim := (f.continuous.tendsto x).comp (strong (by linarith : 0 < p.toReal) x)
  filter_upwards [hlim.eventually (lt_mem_nhds hv)] with s hs
  change ‖f‖ - t*ε/4 < f (cut s x) at hs
  have hu (y : lp E p) (hy : ‖y‖ ≤ 1) : f y - f (cut s y) ≤ ε/2 := by
    let z := cut s x + t • (y - cut s y)
    have h : f z ≤ ‖f‖*(1+t^2) := (le_abs_self (f z)).trans (by
      rw [← Real.norm_eq_abs]
      exact (f.le_opNorm z).trans (mul_le_mul_of_nonneg_left
        (disjoint hp s x y hx.le hy ht h1) (norm_nonneg f)))
    simp only [z,map_add,map_smul,map_sub,smul_eq_mul] at h
    apply le_of_mul_le_mul_left _ ht
    linarith only [hs,h,mul_le_mul_of_nonneg_left hf ht.le]
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm
    (by positivity : 0 ≤ ε/2) ?_) (by linarith)
  intro y hy
  change ‖f (cut s y) - f y‖ ≤ ε/2
  rw [Real.norm_eq_abs,abs_le]
  have hh := hu (-y) (by rw [norm_neg,hy])
  simp only [map_neg] at hh
  constructor <;> linarith [hu y hy.le]

end SumSpace

end SharpMetricCotype.Price
