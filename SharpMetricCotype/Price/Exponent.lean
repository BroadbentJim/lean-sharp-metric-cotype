import SharpMetricCotype.Price.Results

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Real Filter Topology
variable {q C δ : ℝ}

def exponent (q C δ : ℝ) := log (price q C δ) / log (1/δ)

lemma last_term {p : ℕ} (hq : 2 < q) (hp : 0 < p) :
    (q/2)^p ≤ growth q p := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  unfold growth
  rw [sum_range_succ]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => by positivity)

theorem upper_log (hq : 2 < q) (hC : 1 ≤ C) (hδ : 0 < δ) (hδ' : δ < 1) :
    log (price q C δ) ≤ log (2*exp 3) + log C + log (1/δ) * (log C / log (q/2)) := by
  have hw : 1 < q/2 := by linarith
  have hl := Real.log_pos hw
  have hz : 1 < 1/δ := (one_lt_div hδ).mpr hδ'
  have hj := Real.log_pos hz
  have hc := Real.log_nonneg hC
  let p := ⌈log (1/δ) / log (q/2)⌉₊
  have hp : 0 < p := by unfold p; positivity
  have hle : 1/δ ≤ (q/2)^p := by
    have h := (div_le_iff₀ hl).mp (Nat.le_ceil (log (1/δ) / log (q/2)))
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow]
    exact h
  have hs : 1 ≤ 2*δ*growth q p := by
    have ht := (div_le_iff₀ hδ).mp (hle.trans (last_term hq hp))
    linarith

  have hu := feasible_upper hq.le hC hδ hp hs
  have h0 : 0 ≤ price q C δ := le_csInf ⟨_,hu⟩ fun x hx => hx.1
  rcases h0.eq_or_lt with h|h
  · rw [← h,Real.log_zero]
    have : 0 ≤ log (2*exp 3) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le
      (by norm_num) (Real.one_le_exp (by norm_num)))
    positivity
  refine (Real.log_le_log h (price_le hu)).trans ?_
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
  have ht : (p:ℝ) ≤ log (1/δ)/log (q/2) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have he := mul_le_mul_of_nonneg_right ht hc
  rw [add_mul,one_mul,div_mul_eq_mul_div] at he
  rw [← mul_div_assoc]
  linarith

theorem upper_eventually (hq : 2 < q) (hC : 1 ≤ C) {a : ℝ}
    (ha : log C / log (q/2) < a) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), exponent q C δ ≤ a := by
  have ht : Tendsto (fun δ : ℝ => log (1/δ)) (𝓝[>] 0) atTop := by
    simpa only [one_div,Function.comp_def] using Real.tendsto_log_atTop.comp
      (tendsto_inv_nhdsGT_zero (𝕜:=ℝ))
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    ht.eventually (eventually_ge_atTop ((log (2*exp 3)+log C)/(a-log C/log (q/2))))] with δ hδ h1 hh
  change 0 < δ at hδ
  change δ < 1 at h1
  have h := (div_le_iff₀ (sub_pos.mpr ha)).mp hh
  unfold exponent
  apply (div_le_iff₀ (Real.log_pos ((one_lt_div hδ).mpr h1))).mpr
  linarith [upper_log hq hC hδ h1]

theorem price_above_two_upper (hq : 2 < q) (hC : 1 ≤ C) :
    limsup (exponent q C) (𝓝[>] (0:ℝ)) ≤ log C / log (q/2) := by
  by_cases h : IsCoboundedUnder (· ≤ ·) (𝓝[>] (0:ℝ)) (exponent q C)
  · exact le_of_forall_gt_imp_ge_of_dense fun a ha =>
      limsup_le_of_le h (upper_eventually hq hC ha)
  unfold limsup limsSup
  refine (Real.sInf_of_not_bddBelow ?_).trans_le ?_
  · rintro ⟨b,hb⟩
    exact h ⟨b,fun a ha => hb ha⟩
  exact div_nonneg (Real.log_nonneg hC) (Real.log_nonneg (by linarith))

end SharpMetricCotype.Price
