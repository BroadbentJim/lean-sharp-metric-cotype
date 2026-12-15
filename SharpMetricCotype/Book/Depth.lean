import SharpMetricCotype.Book.Powers
noncomputable section
open Finset Enflo Real
open scoped BigOperators
namespace SharpMetricCotype.Book
open Endpoint Lower Transport MeasureTheory

namespace Parameters
variable (P : Parameters)

structure Size (x : ℝ) (n b K : ℕ) : Prop where
  hn : 100 ≤ (n:ℝ)
  hb : 1 ≤ (b:ℝ)
  grid : (n:ℝ) ≤ (b:ℝ)^2
  ceil : (b:ℝ)^2 ≤ 4*n
  le : b ≤ n
  log : x = Real.log n
  large : 1000 ≤ x
  slack : 32 ≤ (1-P.ρ)*x
  kp : 0 < K
  time : P.B^K ≤ x
  roof : x^(P.m K+P.h+P.β+12) ≤ (b:ℝ)^P.margin
  rate : P.ρ^K ≤ (P.R*P.B)^P.β * (Real.log x/x)^P.β

lemma rho_pow (K : ℕ) : P.ρ^K = ((P.B^K)^P.β)⁻¹ := by
  rw [ρ,inv_pow,← Real.rpow_mul_natCast P.Bp.le,mul_comm P.β,Real.rpow_natCast_mul P.Bp.le]

lemma depth {x : ℝ} (hx : 1000 ≤ x) (hl : 1 ≤ Real.log x)
    (hx' : (2*(P.R*P.B))^2 ≤ x) :
    ∃ K : ℕ, 0 < K ∧ P.B^K ≤ x ∧ P.R*P.B^K*Real.log x ≤ x ∧
      P.ρ^K ≤ (P.R*P.B)^P.β * (Real.log x/x)^P.β := by
  have hx0 : 0 < x := by linarith
  have hp := zero_lt_one.trans_le P.Rbig
  have hb := P.Bp
  have hl0 : 0 < Real.log x := by linarith
  let z := x/Real.log x/P.R
  have hz : P.B ≤ z := by
    unfold z
    rw [le_div_iff₀ hp,le_div_iff₀ hl0]
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos hx0)
    rw [Real.log_sqrt hx0.le] at h1
    have h2 := Real.le_sqrt_of_sq_le hx'
    nlinarith only [Real.sq_sqrt hx0.le,
      mul_le_mul_of_nonneg_left (show Real.log x ≤ 2*Real.sqrt x by linarith)
        (mul_pos hp hb).le, mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg x)]
  obtain ⟨K,hK,hs⟩ := exists_nat_pow_near (P.big.le.trans hz) P.big
  have h1 : 0 < K := by
    by_contra! h
    rw [show K = 0 by omega,pow_one] at hs
    exact hs.not_ge hz
  have h2 : P.R*P.B^K*Real.log x ≤ x := by
    unfold z at hK
    rw [le_div_iff₀ hp,le_div_iff₀ hl0] at hK
    linarith
  refine ⟨K,h1,?_,h2,?_⟩
  · exact le_trans (le_mul_of_one_le_left (by positivity) P.Rbig)
      ((le_mul_of_one_le_right (by positivity) hl).trans h2)
  rw [P.rho_pow,← Real.mul_rpow (by positivity) (by positivity),
    ← Real.inv_rpow (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ P.bp.le
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  unfold z at hs
  rw [div_lt_iff₀ hp,div_lt_iff₀ hl0,pow_succ] at hs
  field_simp
  linarith

lemma eventually_size :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ K, P.Size (Real.log n) n ⌈Real.sqrt n⌉₊ K := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [Filter.eventually_ge_atTop (100:ℕ),
    hl.eventually (Filter.eventually_ge_atTop 1000),
    (Real.tendsto_log_atTop.comp hl).eventually (Filter.eventually_ge_atTop 1),
    hl.eventually (Filter.eventually_ge_atTop (32/(1-P.ρ))),
    hl.eventually (Filter.eventually_ge_atTop ((2*(P.R*P.B))^2))]
    with n hn hx hl' hsl hxx
  let x := Real.log n
  let b := ⌈Real.sqrt n⌉₊
  change 1000 ≤ x at hx
  change 1 ≤ Real.log x at hl'
  have hnn : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnp : 0 < (n:ℝ) := by linarith
  have hb : Real.sqrt n ≤ (b:ℝ) := Nat.le_ceil _
  have hb1 : 1 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by linarith)
  have hb0 := hb1.trans hb
  have h2 : (b:ℝ) ≤ 2*Real.sqrt n := by
    unfold b; linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg (n:ℝ))]
  have h3 : (b:ℝ)^2 ≤ 4*n := by
    nlinarith [Real.sq_sqrt hnp.le]
  have h4 : (n:ℝ) ≤ (b:ℝ)^2 := by nlinarith [Real.sq_sqrt hnp.le]
  obtain ⟨K,hk,ht,hf,hr⟩ := P.depth hx hl' hxx
  refine ⟨K,hnn,hb0,h4,h3,?_,rfl,hx,?_,hk,ht,?_,hr⟩
  · exact_mod_cast (show (b:ℝ) ≤ n by nlinarith)
  · exact (div_le_iff₀' (sub_pos.mpr P.rs)).mp hsl
  have hxp : 0 < x := by linarith
  have hbp : 0 < (b:ℝ) := by linarith
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_rpow hxp,Real.log_rpow hbp]
  have hm : x ≤ 2*Real.log b := by
    have h := Real.log_le_log hnp h4
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have hd := one_le_pow₀ (n := K) P.big.le
  have hcost : P.m K+P.h+P.β+12 ≤ (P.C+P.h+P.β+12)*P.B^K := by
    unfold m
    nlinarith only [P.cp,hd,mul_le_mul_of_nonneg_left hd P.hpos.le,
      mul_le_mul_of_nonneg_left hd P.bp.le]
  have hprice : 2*(P.C+P.h+P.β+12) = P.margin * P.R := by
    have := P.margin_pos;unfold R;field_simp
  have hle := mul_le_mul_of_nonneg_right hcost (by linarith : 0 ≤ Real.log x)
  have hu := mul_le_mul_of_nonneg_left (hf.trans hm) P.margin_pos.le
  linarith only [hle,hu,congrArg (fun d => d*P.B^K*Real.log x) hprice]

end Parameters

end SharpMetricCotype.Book
