import SharpMetricCotype.Price.Moving
import SharpMetricCotype.Price.Witness

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Real
namespace Moving
open Two

variable {l β r : ℝ} {K n M : ℕ}

lemma log_count (hl : 0 < l) (hu : l < 1) (hb : 0 < β) (hr : 1 ≤ r)
    (hk : 0 < K) (hb' : β ≤ l^K) (j : ℕ) (hj : j ≤ K) :
    log (Two.count l β r K j) ≤
      j * (log 2 + 2*log (8*r*K/((1-l)*β))) + (j:ℝ)*(j-1)*log l := by
  have h0 := sub_pos.mpr hu
  induction j with
  | zero => simp [Two.count]
  | succ j ih =>
    have he := eps_pos hl hu hb hk j
    have h : eps l β K j ≤ 1 := by
      rw [eps,div_le_iff₀ (by positivity),one_mul]
      have hK : (1:ℝ) ≤ K := by exact_mod_cast hk
      exact (mul_le_of_le_one_left hb.le (by linarith : 1-l ≤ 1)).trans
        (hb'.trans ((pow_le_pow_of_le_one hl.le hu.le (by omega : j ≤ K)).trans
          (le_mul_of_one_le_left (by positivity) hK)))
    let z := (Two.count l β r K j:ℝ)*(8*r/eps l β K j)^2
    have hj' : (1:ℝ) ≤ Two.count l β r K j := by exact_mod_cast count_one hl hu hb hr hk j
    have hz : 1 ≤ z := one_le_mul_of_one_le_of_one_le hj'
      (one_le_pow₀ ((one_le_div he).mpr (by linarith)))
    have hh : (Two.count l β r K (j+1):ℝ) ≤ 2*z := by
      change (⌈z⌉₊:ℝ) ≤ 2*z
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ z)]
    refine (Real.log_le_log (by exact_mod_cast count_one hl hu hb hr hk (j+1)) hh).trans ?_
    have hw : 8*r/eps l β K j = 8*r*K/((1-l)*β)*l^j := by
      unfold eps; field_simp
    unfold z
    rw [log_mul (by norm_num) (by positivity), log_mul (by positivity) (by positivity),
      Real.log_pow,hw, log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    linarith only [ih (by omega)]

def bill (l u : ℝ) (K : ℕ) :=
  2*log (1/l)*K + ((K:ℝ)-1)*(2*u + 3*log (1/l)*K + 2*log (1/l) +
    2*log (8*sqrt 2*K/(1-l)))

lemma fit_of_bill (hl : 0 < l) (hu : l < 1) (hk : 0 < K) (hn : 0 < n)
    (hh : sqrt n ≤ M) (h : bill l (log (M/sqrt n)) K ≤ log n) :
    Two.fit n M K l := by
  have h0 := sub_pos.mpr hu
  have hm : (0:ℝ) < M := lt_of_lt_of_le (by positivity) hh
  let r := (l^K)⁻¹
  have hr : 1 ≤ r := (one_le_inv₀ (by positivity : 0 < l^K)).mpr (pow_le_one₀ hl.le hu.le)
  let β := sqrt n / M / r
  have hb : 0 < β := by unfold β; positivity
  have hb' : β ≤ l^K := by
    unfold β r
    rw [div_inv_eq_mul]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one hm).mpr hh)
  have ht := log_count hl hu hb hr hk hb' (K-1) (by omega)
  have hp : 0 < (Two.count l β r K (K-1):ℝ) := by exact_mod_cast count_one hl hu hb hr hk _
  change (Two.count l β r K (K-1):ℝ)*r^2 ≤ n
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul hp.ne' (by positivity),Real.log_pow]
  refine le_trans (add_le_add_left ht _) (le_trans (le_of_eq ?_) h)
  unfold bill β r
  rw [Nat.cast_sub hk]
  simp (disch := positivity) only [log_div,log_mul,Real.log_sqrt,log_inv,log_pow,
    log_one,Nat.cast_one]
  push_cast
  ring

end Moving

end SharpMetricCotype.Price
