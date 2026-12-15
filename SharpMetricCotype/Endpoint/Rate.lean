import SharpMetricCotype.Endpoint.FiniteTwo
import SharpMetricCotype.Endpoint.Obstruction

/-! Balancing the level count against the cost of local smoothing. -/
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

namespace Square
open Real
variable {β γ x : ℝ} {n : ℕ}

def budget (γ : ℝ) := 65536 + 5*γ
def price (γ : ℝ) := 226 + 202*(4*budget γ)^γ

lemma budget_pos (hγ : 0 < γ) : 0 < budget γ := by unfold budget;positivity

lemma price_pos (hγ : 0 < γ) : 0 < price γ := by
  have h := budget_pos hγ
  unfold price;positivity

lemma slope_log (hγ : 0 < γ) (hx : 0 < x) (hl : 1 ≤ log x) :
    log (growth ((x/log x)^γ)) ≤ budget γ * log x := by
  have h : 0 < log x := by linarith
  rw [growth,log_mul (by norm_num) (by positivity),log_pow,log_rpow (by positivity)]
  have hlog : log (x/log x) ≤ log x :=
    log_le_log (by positivity) (div_le_self hx.le hl)
  have hb := log_le_sub_one_of_pos (show (0:ℝ) < 65536 by norm_num)
  unfold budget
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hlog hγ.le]

lemma time_choice (hγ : 0 < γ) (hx : 0 < x) (hl : 1 ≤ log x) :
    ∃ T : ℕ, x/log x ≤ 4*budget γ*2^T ∧
      (0 < T → (2:ℝ)^T * log (growth ((x/log x)^γ)) ≤ x/2) := by
  have h : 0 < log x := by linarith
  have hb := budget_pos hγ
  let z := x/log x/(2*budget γ)
  obtain ⟨T,hT,hT'⟩ := exists_nat_pow_near (le_max_left (1:ℝ) z) (by norm_num : (1:ℝ) < 2)
  refine ⟨T,?_,?_⟩
  · have he : z < 2^(T+1) := (le_max_right _ _).trans_lt hT'
    rw [pow_succ] at he
    unfold z at he
    have hu := (div_lt_iff₀ (by positivity : 0 < 2*budget γ)).mp he
    linarith
  intro ht
  have hh : (1:ℝ) < 2^T := one_lt_pow₀ (by norm_num) ht.ne'
  have hm : (2:ℝ)^T ≤ z := (le_max_iff.mp hT).resolve_left hh.not_ge
  unfold z at hm
  rw [le_div_iff₀ (by positivity : 0 < 2*budget γ),le_div_iff₀ h] at hm
  exact (mul_le_mul_of_nonneg_left (slope_log hγ hx hl) (by positivity : 0 ≤ (2:ℝ)^T)).trans
    (by linarith)

lemma ratio (hg : 1/2 ≤ γ) : ((2:ℝ)^γ)⁻¹ ≤ 3/4 := by
  have h := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hg
  rw [← sqrt_eq_rpow] at h
  rw [inv_eq_one_div,div_le_iff₀ (by positivity : (0:ℝ) < 2^γ)]
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg 2]

lemma price_bound {T : ℕ} (hβ : 0 < β) (hg : β ≤ γ) (hx : 0 < x) (hl : 1 ≤ log x)
    (ht : x/log x ≤ 4*budget γ*2^T) :
    let w := (x/log x)^γ
    202*(1/w + ((2:ℝ)^γ)⁻¹ ^ T) + 4*(6/w) ≤ price γ * (log x/x)^β := by
  have h : 0 < log x := by linarith
  have hγ := hβ.trans_le hg
  have hA := budget_pos hγ
  have hz : log x / x ≤ 1 :=
    (div_le_one hx).mpr (by linarith [log_le_sub_one_of_pos hx])
  have h1 : 1/(x/log x)^γ ≤ (log x/x)^β := by
    rw [one_div,← Real.inv_rpow (by positivity),inv_div]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hz hg
  have h2 : ((2:ℝ)^γ)⁻¹ ^ T ≤ (4*budget γ)^γ * (log x/x)^β := by
    rw [inv_pow,← Real.rpow_mul_natCast (by norm_num),mul_comm γ,
      Real.rpow_natCast_mul (by norm_num)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
    rw [← div_eq_mul_one_div,inv_le_iff_one_le_mul₀ (by positivity),
      div_mul_eq_mul_div,one_le_div (by positivity),← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) ht hγ.le
  dsimp only [price]
  rw [div_eq_mul_one_div (6:ℝ)]
  linarith only [h1,h2]

lemma finite_rate_two (hβ : 0 < β) (hn : 0 < n) (hx : 0 < log n) (hl : 1 ≤ log (log n)) :
    let γ := max β (1/2)
    Nonempty (Piece n (side n) 2 (liftCost*2^γ)
      (edge 2 (price γ) ((log (log n)/log n)^β) n)) := by
  intro γ
  have hg : β ≤ γ := le_max_left _ _
  have hγ := hβ.trans_le hg
  let b := ⌈sqrt n⌉₊
  have hb : sqrt n ≤ (b:ℝ) := Nat.le_ceil _
  let : NeZero (4*b) := ⟨(side_pos hn).ne'⟩
  have hs : (n:ℝ) ≤ (b:ℝ)^2 := by
    simpa only [Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ))] using
      pow_le_pow_left₀ (sqrt_nonneg _) hb 2
  obtain ⟨T,hT,hfit⟩ := time_choice hγ hx hl
  let w := (log n / log (log n))^γ
  have h1 : 0 < log (log n) := by linarith
  have hw : 1 ≤ w :=
    Real.one_le_rpow ((one_le_div h1).mpr (by linarith [log_le_sub_one_of_pos hx])) hγ.le
  have hf (ht : 0 < T) : growth w ^ (2^T : ℕ) ≤ (b:ℝ) := by
    refine le_trans ?_ hb
    rw [← Real.log_le_log_iff (by unfold growth; positivity) (by positivity),
      Real.log_pow,Real.log_sqrt (by positivity)]
    push_cast
    exact hfit ht
  obtain ⟨P⟩ := finite_two hs hw (by positivity) (ratio (show 1/2 ≤ γ from le_max_right _ _)) hf
  have hh : liftCost / (2^γ)⁻¹ = liftCost*2^γ := by rw [div_inv_eq_mul]
  rw [← hh]
  refine ⟨{ X := P.X, cot := P.cot, f := P.f, lengths := ⟨P.lengths.far,?_⟩ }⟩
  intro x u
  refine (P.lengths.near x u).trans ?_
  simpa only [edge,div_self (by norm_num : (2:ℝ) ≠ 0),sub_self,neg_zero,
    Real.rpow_zero,mul_one] using price_bound hβ hg hx hl hT

end Square

end SharpMetricCotype.Endpoint
