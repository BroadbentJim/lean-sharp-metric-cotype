import SharpMetricCotype.Price.TwoPrice

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Real Filter
variable {q C δ Γ G c : ℝ}

theorem Feasible.mono (h : Feasible q C δ Γ) (hq : 0 < q) (hg : Γ ≤ G) :
    Feasible q C δ G := by
  obtain ⟨hΓ,A,hA,h⟩ := h
  refine ⟨hΓ.trans hg,A,hA,fun n hn => ?_⟩
  obtain ⟨m,hm,h4,hs,ha⟩ := h n hn
  exact ⟨m,hm,h4,hs,fun X _ _ _ hx => weaken hq hΓ (ha X hx) hg⟩

def excess (C Γ : ℝ) := sInf {δ : ℝ | 0 < δ ∧ Feasible 2 C δ Γ}

def inverseRate (C Γ : ℝ) := excess C Γ * log Γ

lemma feasible_inverse (hC : 1 ≤ C) (hc : log C / 2 < c) :
    ∀ᶠ Γ in atTop, 0 < c / log Γ ∧ Feasible 2 C (c/log Γ) Γ := by
  have hl := Real.log_nonneg hC
  have h : 0 < c := by linarith
  let a := log (2*exp 3) + log C
  have h1 : 0 < 2*c-log C := by linarith
  filter_upwards [eventually_gt_atTop 1,Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (2*c*a/(2*c-log C)))] with Γ hΓ he
  have hG := Real.log_pos hΓ
  have hd : 0 < c / log Γ := by positivity
  refine ⟨hd,(feasible_upper le_rfl hC hd (depth_pos hd) (depth_ok hd)).mono
    (by norm_num) ?_⟩
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
  have hh : (depth (c/log Γ):ℝ) ≤ log Γ / (2*c) + 1 := by
    unfold depth
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans_eq ?_
    field_simp
  have ht := mul_le_mul_of_nonneg_right hh hl
  have hw := (div_le_iff₀ h1).mp he
  unfold a at hw
  field_simp at ht
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*c)
  linarith

lemma inverse_upper (hC : 1 ≤ C) (hc : log C / 2 < c) :
    ∀ᶠ Γ in atTop, inverseRate C Γ ≤ c := by
  filter_upwards [feasible_inverse hC hc,eventually_gt_atTop 1] with Γ h hΓ
  have hG := Real.log_pos hΓ
  rw [inverseRate,← le_div_iff₀ hG]
  exact csInf_le (s:={δ : ℝ | 0 < δ ∧ Feasible 2 C δ Γ})
    ⟨0,fun _ ht => ht.1.le⟩ h

lemma inverse_lower (hC : sqrt 2 < C) (hc : c < log (C/sqrt 2)/2) :
    ∀ᶠ Γ in atTop, c ≤ inverseRate C Γ := by
  have h1 : 1 ≤ C := (Real.one_le_sqrt.mpr (by norm_num)).trans hC.le
  have hl := Real.log_pos ((one_lt_div (by positivity : 0 < sqrt 2)).mpr hC)
  have ha : 0 < log (C/sqrt 2)-2*c := by linarith
  filter_upwards [feasible_inverse h1 (show log C/2 < log C/2+1 by linarith),
    eventually_gt_atTop 1,Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (2*c*log 44/(log (C/sqrt 2)-2*c)))] with Γ he hΓ ht
  have hG := Real.log_pos hΓ
  have h := (div_le_iff₀ ha).mp ht
  rw [inverseRate,← div_le_iff₀ hG]
  apply le_csInf (s:={δ : ℝ | 0 < δ ∧ Feasible 2 C δ Γ}) ⟨_,he⟩
  rintro δ ⟨hd,hf⟩
  have hle := Real.log_le_log (by positivity) ((price_two hC hd).1.trans (price_le hf))
  rw [Real.log_div (by positivity) (by norm_num),Real.log_pow] at hle
  have hw := mul_le_mul_of_nonneg_right (Nat.le_ceil (1/(2*δ))) hl.le
  change 1/(2*δ)*_ ≤ (depth δ:ℝ)*_ at hw
  have hu : log (C/sqrt 2) ≤ 2*δ*(log Γ + log 44) := by
    have hh : 1/(2*δ)*log (C/sqrt 2) ≤ log Γ + log 44 := by linarith
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)] at hh
    linarith
  apply (div_le_iff₀ hG).mpr
  apply le_of_mul_le_mul_left _ (by positivity : 0 < log Γ + log 44)
  linarith only [h,mul_le_mul_of_nonneg_right hu hG.le]

theorem fixed_constant (hC : sqrt 2 < C) :
    log (C/sqrt 2)/2 ≤ liminf (inverseRate C) atTop ∧
    liminf (inverseRate C) atTop ≤ limsup (inverseRate C) atTop ∧
    limsup (inverseRate C) atTop ≤ log C/2 := by
  have h1 : 1 ≤ C := (Real.one_le_sqrt.mpr (by norm_num)).trans hC.le
  have h := isBoundedUnder_of_eventually_le (inverse_upper h1
    (show log C/2 < log C/2+1 by linarith))
  have g := isBoundedUnder_of_eventually_ge (inverse_lower hC
    (show log (C/sqrt 2)/2-1 < log (C/sqrt 2)/2 by linarith))
  exact ⟨le_of_forall_lt_imp_le_of_dense fun _ ha =>
    le_liminf_of_le h.isCoboundedUnder_ge (inverse_lower hC ha),
    liminf_le_limsup h g, le_of_forall_gt_imp_ge_of_dense fun _ ha =>
      limsup_le_of_le g.isCoboundedUnder_le (inverse_upper h1 ha)⟩

end SharpMetricCotype.Price
