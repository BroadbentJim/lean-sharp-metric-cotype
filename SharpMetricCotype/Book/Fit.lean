import SharpMetricCotype.Book.Scales
noncomputable section
open Finset Enflo Real
open scoped BigOperators
namespace SharpMetricCotype.Book
open Endpoint Lower Transport MeasureTheory

namespace Parameters
variable (P : Parameters)

namespace Size
variable {P} {x : ℝ} {n b K : ℕ} (h : P.Size x n b K)
include h

lemma floor : (x^P.β)⁻¹ ≤ P.ρ^K := by
  rw [P.rho_pow]
  have := P.Bp
  exact (inv_le_inv₀ (by have := h.xp;positivity) (by positivity)).mpr
    (Real.rpow_le_rpow (by positivity) h.time P.bp.le)

lemma residue :
    4 * P.tolerance x * ((P.tolerance x)⁻¹)^P.α * liftCost ≤ (1-P.ρ)/4*P.ρ^K := by
  have hp := h.xp
  have hg : 0 < 1-P.ρ := sub_pos.mpr P.rs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.floor (by positivity))
  rw [tolerance,← Real.rpow_neg hp.le,neg_neg,← Real.rpow_mul hp.le,
    mul_assoc (4:ℝ) _ (x^(P.h*P.α)),← Real.rpow_add hp]
  have hs := Real.rpow_le_rpow_of_exponent_le h.x1 (by
    linarith [P.absorb] : -P.h+P.h*P.α ≤ -(1+P.β))
  have hc := liftCost_pos
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs
    (by norm_num : (0:ℝ) ≤ 4)) hc.le).trans ?_
  rw [Real.rpow_neg hp.le, Real.rpow_add hp,Real.rpow_one]
  field_simp
  linarith [cost_le,h.slack]

lemma reading : x^P.m K*(1/b) ≤ (1/(b:ℝ))^P.α*P.ρ^K := by
  have hx := h.xp
  have hb := h.bp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.floor (by positivity))
  have hu := h.under (by linarith [P.hpos] : P.m K+P.β ≤ P.m K+P.h+P.β+12)
    (min_le_right P.α (1-P.α))
  rw [Real.rpow_add hx,Real.rpow_sub hb,Real.rpow_one] at hu
  rw [one_div,Real.inv_rpow hb.le]
  field_simp at hu ⊢
  exact hu

lemma tail : (1/(n:ℝ))^P.α ≤ (1/(b:ℝ))^P.α*P.ρ^K := by
  have hx := h.xp
  have hb := h.bp
  have hn := h.np
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.floor (by positivity))
  have hu := h.under (by linarith [P.hpos,P.mp K] : 1+P.β ≤ P.m K+P.h+P.β+12)
    (min_le_left P.α (1-P.α))
  rw [Real.rpow_add hx,Real.rpow_one] at hu
  have hw : (4:ℝ)^P.α ≤ x :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
      P.asmall.le).trans (by rw [Real.rpow_one];linarith [h.large])
  have h1 : ((b:ℝ)/n)^P.α ≤ (4/(b:ℝ))^P.α :=
    Real.rpow_le_rpow (by positivity) ((div_le_div_iff₀ hn hb).mpr
      (by linarith [h.ceil,sq (b:ℝ)])) P.ap.le
  rw [Real.div_rpow hb.le hn.le,Real.div_rpow (by norm_num) hb.le] at h1
  have hh : (4:ℝ)^P.α*x^P.β ≤ (b:ℝ)^P.α :=
    (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ x^P.β)).trans hu
  rw [one_div,one_div,Real.inv_rpow hb.le,Real.inv_rpow hn.le]
  have hr := (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ x^P.β)).trans
    (show (4:ℝ)^P.α/(b:ℝ)^P.α*x^P.β ≤ 1 by field_simp;exact hh)
  field_simp at hr ⊢
  linarith

lemma small : (P.tolerance x)^P.α ≤ P.ρ^K := by
  refine le_trans ?_ h.floor
  rw [tolerance,← Real.rpow_mul h.xp.le,← Real.rpow_neg h.xp.le]
  exact Real.rpow_le_rpow_of_exponent_le h.x1 (by linarith [P.small])

lemma count : (K:ℝ)*P.tolerance x ≤ P.ρ^K := by
  have hx := h.xp
  refine (mul_le_mul_of_nonneg_right h.clock (by unfold tolerance;positivity :
    0 ≤ P.tolerance x)).trans (le_trans ?_ h.floor)
  rw [tolerance,← Real.rpow_neg hx.le]
  nth_rw 1 [← Real.rpow_one x]
  rw [← Real.rpow_add hx]
  exact Real.rpow_le_rpow_of_exponent_le h.x1 (by linarith [P.hp])

theorem fits [NeZero (4*b)]  :
    h.schedule.model.Fits h.schedule.cost P.α P.ρ :=
  h.schedule.fits h.residue h.reading h.tail h.small h.count (fun i => (P.pay h.xp i).le)

end Size

end Parameters

end SharpMetricCotype.Book
