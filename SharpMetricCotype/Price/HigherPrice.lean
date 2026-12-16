import SharpMetricCotype.Price.Slopes

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Endpoint Lower Filter Topology Real
variable {q C δ : ℝ} {K : ℕ}

lemma strict_depth {d B : ℝ} (hd : 0 < d) (hb : 1 < B) (hδ : 0 < δ)
    (hs : δ < d/B) :
    ∃ K : ℕ, 0 < K ∧ δ < d/B^K ∧ (log d + log (1/δ))/log B - 1 ≤ K := by
  have hp := Real.log_pos hb
  have h0 := zero_lt_one.trans hb
  let t := log (d/δ)/log B
  have ht : 1 < t := by
    unfold t
    rw [one_lt_div hp,Real.log_lt_log_iff h0 (by positivity)]
    rw [lt_div_iff₀ hδ]
    linarith [(lt_div_iff₀ h0).mp hs]
  have h : 1 < ⌈t⌉₊ := by exact_mod_cast ht.trans_le (Nat.le_ceil _)
  let k := ⌈t⌉₊-1
  have he : (k:ℝ) = (⌈t⌉₊:ℝ)-1 := by unfold k; rw [Nat.cast_sub h.le,Nat.cast_one]
  have hu : (k:ℝ) < t := by rw [he];linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ t)]
  refine ⟨k,by unfold k;omega,?_,?_⟩
  · have h1 : B^k < d/δ := by
      rw [← Real.log_lt_log_iff (by positivity) (by positivity),Real.log_pow]
      exact (lt_div_iff₀ hp).mp hu
    rw [lt_div_iff₀ (by positivity)]
    linarith [(lt_div_iff₀ hδ).mp h1]
  rw [he,one_div,Real.log_inv,← sub_eq_add_neg,← Real.log_div hd.ne' hδ.ne']
  exact sub_le_sub (Nat.le_ceil _) le_rfl

def powerLow (q C : ℝ) := log (ratio C)/log (1+q/2)

theorem lower_eventually (hq : 2 < q) (hc : 2*liftCost < C) {a : ℝ}
    (ha : a < powerLow q C) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), a ≤ exponent q C δ := by
  let P := design hq
  let d := P.margin/128
  let m := powerLow q C
  have hd : 0 < d := div_pos P.margin_pos (by norm_num)
  have hb := P.bp
  have hz := Real.log_pos (ratio_pos hc)
  have hr := zero_lt_one.trans (ratio_pos hc)
  have hC : 0 < C := by linarith [liftCost_pos]
  have hu := sub_pos.mpr ((div_lt_one hC).mpr (by linarith [liftCost_pos] : liftCost < C))
  have hp : 0 < prefactor q C := by unfold prefactor; positivity
  have ht : Tendsto (fun δ : ℝ => log (1/δ)) (𝓝[>] 0) atTop := by
    simpa only [one_div,Function.comp_def] using Real.tendsto_log_atTop.comp
      (tendsto_inv_nhdsGT_zero (𝕜:=ℝ))
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (div_pos hd hb)), ht.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_ge_atTop
      ((log (ratio C)-log (prefactor q C)-log d*m)/(m-a)))] with δ hδ hs h0 hh
  change 0 < δ at hδ
  obtain ⟨K,hk,hk',he⟩ := strict_depth hd P.big hδ hs
  have h1 : δ < P.δ K := by unfold d at hk'; rw [div_div] at hk'; exact hk'
  have h2 := Real.log_le_log (mul_pos hp (pow_pos hr K)) (higher_finite hq hc hδ hk h1)
  rw [Real.log_mul hp.ne' (by positivity),Real.log_pow] at h2
  have h3 := mul_le_mul_of_nonneg_right he hz.le
  rw [sub_mul,one_mul,div_mul_eq_mul_div,mul_div_assoc,
    show log (ratio C)/log P.B = m by unfold P; rw [design_base];rfl] at h3
  apply (le_div_iff₀ h0).mpr
  linarith only [(div_le_iff₀ (show 0 < m-a from sub_pos.mpr ha)).mp hh,h2,h3]

theorem price_above_two (hq : 2 < q) (hc : 2*liftCost < C) :
    log (C/(2*liftCost))/log (1+q/2) ≤ liminf (exponent q C) (𝓝[>] (0:ℝ)) ∧
    liminf (exponent q C) (𝓝[>] (0:ℝ)) ≤ limsup (exponent q C) (𝓝[>] (0:ℝ)) ∧
    limsup (exponent q C) (𝓝[>] (0:ℝ)) ≤ log C / log (q/2) := by
  have h := isBoundedUnder_of_eventually_le (upper_eventually hq (higher_C hc)
    (show log C/log (q/2) < log C/log (q/2)+1 by linarith))
  have g := isBoundedUnder_of_eventually_ge (lower_eventually hq hc
    (show powerLow q C-1 < powerLow q C by linarith))
  exact ⟨le_of_forall_lt_imp_le_of_dense fun _ ha =>
    le_liminf_of_le h.isCoboundedUnder_ge (lower_eventually hq hc ha),
    liminf_le_limsup h g,price_above_two_upper hq (higher_C hc)⟩

end SharpMetricCotype.Price
