import SharpMetricCotype.Price.Small

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Endpoint Lower Book Real Projected
namespace Design
variable (P : Design)
def mainBill (K : ℕ) := (4+2*(2^P.rho+K)*(K+1:ℝ)^P.α)*scale P.α
def auxBill (K : ℕ) := 1/P.α + (8+2*K)*scale P.α
def extra (K : ℕ) (l : ℝ) :=
  4*P.α*((∑ i ∈ range K, l^i)*(1/P.α+P.mainBill K) +
    l^K/(1-l)*P.mainBill K + P.auxBill K)

namespace Size
variable {P : Design} {x L : ℝ} {n b K : ℕ} (h : P.Size x n b K)
include h

variable [NeZero (4*b)]

lemma obs (a : ℝ) (ha : 0 < a) :
    (∑ i, (h.schedule.cost i)^(1-P.α) * (a*(1/b:ℝ)*h.schedule.D i)^P.α * scale P.α) ≤
      K * a^P.α * scale P.α * (2*P.tiny x n b) := by
  have hs := P.scale_p
  have hb := h.bp
  refine le_trans (sum_le_sum (g:=fun _ => a^P.α * scale P.α * (2*P.tiny x n b)) ?_) ?_
  · intro i _
    have hd : 0 < h.schedule.D i := h.schedule.model.Dp i
    have he : h.schedule.cost i ^ (1-P.α) * h.schedule.D i ^ P.α = P.tolerance x := by
      change (1/P.width x i)^(1-P.α) * ((x^2)^2/P.threshold x i)^P.α = _
      rw [← pow_mul]
      exact P.pay h.xp i
    rw [Real.mul_rpow (by positivity) hd.le,Real.mul_rpow ha.le (by positivity)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h.obs_small
      (by positivity : 0 ≤ a^P.α * scale P.α))
    rw [← he]
    ring
  simp [mul_assoc]

omit [NeZero (4*b)] in
lemma tail_bill : (2:ℝ)^(1-P.α)*(2/(n:ℝ))^P.α * scale P.α ≤
    4*scale P.α*P.tiny x n b := by
  have hs := P.scale_p
  rw [show 2/(n:ℝ) = 2*(1/(n:ℝ)) by ring,Real.mul_rpow (by norm_num) (by positivity),
    ← mul_assoc,← Real.rpow_add (by norm_num),sub_add_cancel,Real.rpow_one]
  linarith only [mul_le_mul_of_nonneg_left h.tail_small hs.le]

lemma main_bill : commonCost h.schedule.model h.schedule.cost P.α ≤
    P.mainBill K * P.tiny x n b := by
  let a := (K+1:ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hb := h.bp
  have he : 0 < P.tolerance x := h.schedule.ep
  have hs := P.scale_p
  have ht : (2:ℝ)^P.rho*(a*(1/b:ℝ)*P.tolerance x)^P.α*scale P.α ≤
      2^P.rho*a^P.α*scale P.α*(2*P.tiny x n b) := by
    rw [Real.mul_rpow (by positivity) he.le,Real.mul_rpow ha.le (by positivity)]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h.main_small
      (by positivity : 0 ≤ 2^P.rho*a^P.α*scale P.α))
  refine (add_le_add h.tail_bill (add_le_add ht (h.obs a ha))).trans_eq ?_
  unfold mainBill a
  ring

lemma aux_bill : P.w x*h.schedule.model.capSum h.schedule.cost P.α K ≤
    P.auxBill K*P.tiny x n b := by
  have hb := h.bp
  have hs := P.scale_p
  have ha := P.ap
  have ht : (2:ℝ)^(1-P.α)*((1/b:ℝ)*2)^P.α*scale P.α =
      2*(1/b:ℝ)^P.α*scale P.α := by
    rw [mul_comm (1/b:ℝ),Real.mul_rpow (by norm_num) (by positivity),
      ← mul_assoc,← Real.rpow_add (by norm_num),sub_add_cancel,Real.rpow_one]
  have ho := h.obs 1 zero_lt_one
  simp only [one_mul,Real.one_rpow,mul_one] at ho
  have htag : h.schedule.model.tag K = 2 := by change (if K < K then _ else _) = _;simp
  have h0 := h.tp
  have h1 := mul_le_mul_of_nonneg_left h.read_small (by positivity : 0 ≤ 1/P.α)
  have h2 := mul_le_mul_of_nonneg_left h.aux_small hs.le
  unfold Model.capSum
  rw [htag]
  refine (mul_le_mul_of_nonneg_left (add_le_add h1 (add_le_add h.tail_bill
    (add_le_add (le_of_eq ht) ho))) h.wp.le).trans ?_
  unfold auxBill
  linarith only [h2,mul_le_mul_of_nonneg_right h.ws
    (by positivity : 0 ≤ 1/P.α*P.tiny x n b + 4*scale P.α*P.tiny x n b +
      K*scale P.α*(2*P.tiny x n b))]


lemma bill {l : ℝ} (hl : 0 < l) (hu : l < 1) (hL : 2 < L) :
    h.schedule.bound l L (P.w x) P.α ≤
      (P.extra K l*x^(-P.margin) + 4*2^(P.rho/2)*(l*L)^K/((1-l)*P.rho))*P.unit n b := by
  have hL' : 0 < L := by linarith
  have ha := P.ap
  have hu' := sub_pos.mpr hu
  have hh := mul_le_mul_of_nonneg_left h.read_small (by positivity : 0 ≤ 1/P.α)
  have hs : 0 ≤ ∑ i ∈ range K, l^i := sum_nonneg fun i _ => by positivity
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add hh h.main_bill) hs)
    (mul_le_mul_of_nonneg_left (add_le_add (le_of_eq (P.final_cost h.np h.bp (pow_pos hL' K)))
      h.main_bill) (by positivity : 0 ≤ l^K/(1-l)))) h.aux_bill)
        (by positivity : 0 ≤ 4*P.α)) ?_
  apply le_of_eq
  rw [extra,tiny,mul_pow]
  have hr := P.a1
  have he : scale P.α = 1/P.rho/P.α := (eq_div_iff ha.ne').mpr ((mul_comm _ _).trans P.identity)
  rw [he]
  field_simp
  ring

end Size
end Design

end SharpMetricCotype.Price
