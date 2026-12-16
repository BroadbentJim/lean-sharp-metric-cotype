import SharpMetricCotype.Price.Scale

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Endpoint Lower Book Real
namespace Design
namespace Size
variable {P : Design} {x L : ℝ} {n b K : ℕ} (h : P.Size x n b K)
include h

lemma wp : 0 < P.w x := Real.rpow_pos_of_pos h.xp _
lemma ws : P.w x ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos h.x1 (by linarith [P.a1] : -(3*P.rho) ≤ 0)
lemma tp : 0 < P.tiny x n b := mul_pos (Real.rpow_pos_of_pos h.xp _)
  (div_pos (Real.rpow_pos_of_pos h.np _) h.bp)
lemma unit_p : 0 < P.unit n b := div_pos (Real.rpow_pos_of_pos h.np _) h.bp

lemma read_small : x^P.m K * (1/b:ℝ) ≤ P.tiny x n b := by
  have hx := h.xp
  have hn := h.np
  have hb := h.bp
  rw [tiny,unit,← mul_div_assoc,← mul_div_assoc,mul_one,div_le_div_iff_of_pos_right hb,
    h.root,← Real.rpow_mul hn.le,← Real.rpow_mul hn.le,← Real.rpow_add hn]
  apply Real.rpow_le_rpow_of_exponent_le h.n1
  have hm := mul_le_mul_of_nonneg_left (show P.margin ≤ P.rho from min_le_right _ _) (P.pos K).le
  linarith [P.roof K,mul_le_mul_of_nonneg_right (P.asmall' K) P.a1.le,P.a1]

lemma tail_small : (1/(n:ℝ))^P.α ≤ 2*P.tiny x n b := by
  have hn := h.np
  have hb := h.bp
  rw [tiny,unit,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ hb]
  refine le_trans (mul_le_mul_of_nonneg_left h.ceil (by positivity)) ?_
  rw [mul_left_comm,one_div,Real.inv_rpow hn.le,← Real.rpow_neg hn.le,h.root,← Real.rpow_mul hn.le,
    ← Real.rpow_add hn,← Real.rpow_add hn]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.rpow_le_rpow_of_exponent_le h.n1
  have hm := mul_le_mul_of_nonneg_left (show P.margin ≤ P.α from min_le_left _ _) (P.pos K).le
  unfold rho
  linarith [P.dsmall K,mul_le_mul_of_nonneg_right (P.asmall' K) P.ap.le,P.ap]

lemma weighted_small {z : ℝ} (hz : z ≤ -(3*P.margin)) :
    (1/(b:ℝ))^P.α * x^z ≤ 2*P.tiny x n b := by
  have hn := h.np
  have hb := h.bp
  have hx := h.xp
  have hh : (1/(b:ℝ))^P.α * b = (b:ℝ)^P.rho := by
    rw [one_div,Real.inv_rpow hb.le,← Real.rpow_neg hb.le,rho,Real.rpow_sub hb,Real.rpow_one,
      Real.rpow_neg hb.le,div_eq_inv_mul]
  rw [tiny,unit,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ hb,mul_right_comm,hh]
  have ht := Real.rpow_le_rpow (by positivity) h.ceil P.a1.le
  rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul hn.le] at ht
  have h2 : (2:ℝ)^P.rho ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) P.r1.le).trans_eq (Real.rpow_one _)
  refine le_trans (mul_le_mul_of_nonneg_right (ht.trans
    (mul_le_mul_of_nonneg_right h2 (by positivity))) (Real.rpow_pos_of_pos hx z).le) ?_
  rw [mul_assoc,h.root,← Real.rpow_mul hn.le,← Real.rpow_mul hn.le,← Real.rpow_add hn,← Real.rpow_add hn]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h.n1
    (by linarith only [P.link K,mul_le_mul_of_nonneg_left hz (P.pos K).le])) (by norm_num)

lemma obs_small : (1/(b:ℝ))^P.α * P.tolerance x ≤ 2*P.tiny x n b :=
  h.weighted_small (by linarith [show P.margin ≤ P.α from min_le_left _ _,P.asmall] :
    -(6:ℝ) ≤ -(3*P.margin))

lemma main_small : (1/(b:ℝ))^P.α * (P.tolerance x)^P.α ≤ 2*P.tiny x n b := by
  rw [tolerance,← Real.rpow_mul h.xp.le]
  exact h.weighted_small (by linarith [show P.margin ≤ P.α from min_le_left _ _,P.ap])

lemma aux_small : (1/(b:ℝ))^P.α * P.w x ≤ 2*P.tiny x n b :=
  h.weighted_small (by linarith [show P.margin ≤ P.rho from min_le_right _ _] :
    -(3*P.rho) ≤ -(3*P.margin))

end Size
end Design

end SharpMetricCotype.Price
