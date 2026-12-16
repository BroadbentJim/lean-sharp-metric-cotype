import SharpMetricCotype.Price.Costs

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Endpoint Lower Book Real Filter Topology
namespace Design
variable (P : Design) {l L C x : ℝ} {K : ℕ}

def fee (K : ℕ) (l L : ℝ) :=
  (∑ i ∈ range K, l^i) * ((Agenda.loss L K)^P.α*liftCost)

lemma payment (hL : 2 < L) (hx : 0 < x)
    (h : P.fee K l L * P.w x ≤ C - liftCost) :
    Agenda.payment l L (P.tolerance x) P.α K + P.w x*liftCost ≤ C*P.w x := by
  have he : 0 < P.tolerance x := Real.rpow_pos_of_pos hx _
  have hw : 0 < P.w x := Real.rpow_pos_of_pos hx _
  have ht : P.tolerance x/(P.tolerance x)^P.α = P.w x*P.w x := by
    rw [tolerance,w,← Real.rpow_mul hx.le,← Real.rpow_sub hx,← Real.rpow_add hx]
    congr 1
    unfold rho
    ring
  have h1 : Agenda.payment l L (P.tolerance x) P.α K = P.fee K l L*(P.w x*P.w x) := by
    rw [Agenda.payment,Real.div_rpow (Agenda.cost_pos hL K).le he.le,fee,← ht]
    ring
  rw [h1]
  linarith only [mul_le_mul_of_nonneg_right h hw.le]

def target (K : ℕ) (l L : ℝ) := 8*(l*L)^K/((1-l)*P.rho)
def spare (K : ℕ) (l L : ℝ) :=
  P.target K l L - 4*2^(P.rho/2)*(l*L)^K/((1-l)*P.rho)

lemma spare_pos (K : ℕ) (hl : 0 < l) (hu : l < 1) (hL : 2 < L) : 0 < P.spare K l L := by
  have h : 0 < L := by linarith
  have h2 : (2:ℝ)^(P.rho/2) < 2 := (Real.rpow_lt_rpow_of_exponent_lt
    (by norm_num : (1:ℝ)<2) (by linarith [P.r1] : P.rho/2 < 1)).trans_eq (Real.rpow_one _)
  have := P.a1
  have := sub_pos.mpr hu
  unfold spare target
  rw [sub_pos,div_lt_div_iff_of_pos_right (by positivity)]
  exact mul_lt_mul_of_pos_right (by linarith) (by positivity)

lemma room {n : ℕ} (hn : 4 ≤ (n:ℝ)) (hx : x = (n:ℝ)^P.a K)
    (h1 : 1000 ≤ x) (hk : (K:ℝ) ≤ x) (hh : 4/P.a K ≤ x) :
    P.Size x n ⌈(n:ℝ)^(1/2+P.δ K)⌉₊ K := by
  have hp : 0 < (n:ℝ) := by linarith
  have hx' : 0 < x := by linarith
  have h2 : 1 ≤ (n:ℝ) := by linarith
  have hb : √(n:ℝ) ≤ (n:ℝ)^(1/2+P.δ K) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le h2 (by linarith [P.dp K])
  have hb1 := (Real.one_le_sqrt.mpr h2).trans hb
  refine ⟨hn,hb1.trans (Nat.le_ceil _),?_,?_,hx,h1,hk,?_⟩
  · exact (Real.sqrt_le_iff.mp (hb.trans (Nat.le_ceil _))).2
  · linarith [Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hp (1/2+P.δ K)).le]
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_exp]
  have he : Real.log x = P.a K*Real.log n := by rw [hx,Real.log_rpow hp]
  have ht := Real.log_le_sub_one_of_pos hx'
  have ha := P.pos K
  push_cast
  apply le_of_mul_le_mul_left _ ha
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp hh) hx'.le,he,ht]

theorem eventually (K : ℕ) (hl : 0 < l) (hu : l < 1) (hL : 2 < L) (hc : liftCost < C) :
    ∀ᶠ x : ℝ in atTop, 1000 ≤ x ∧ (K:ℝ) ≤ x ∧ 4/P.a K ≤ x ∧
      2*L^K ≤ x ∧ 2*Grids.factor L ≤ x ∧
      P.fee K l L * P.w x ≤ C-liftCost ∧ P.extra K l*x^(-P.margin) ≤ P.spare K l L := by
  have ht : Tendsto (fun x => P.fee K l L * P.w x) atTop (𝓝 0) := by
    simpa only [mul_zero,w] using (tendsto_rpow_neg_atTop
      (mul_pos (by norm_num : (0:ℝ)<3) P.a1)).const_mul (P.fee K l L)
  have ht' : Tendsto (fun x : ℝ => P.extra K l*x^(-P.margin)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop P.margin_pos).const_mul (P.extra K l)
  exact (eventually_ge_atTop _).and ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and
    ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((ht.eventually (ge_mem_nhds (sub_pos.mpr hc))).and
        (ht'.eventually (ge_mem_nhds (P.spare_pos K hl hu hL))))))))

end Design

end SharpMetricCotype.Price
