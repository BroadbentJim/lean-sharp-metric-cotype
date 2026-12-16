import SharpMetricCotype.Price.Side

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Filter Topology Real
namespace Moving
variable {c d l ε T u J C z : ℝ}

lemma log_small {a : ℝ} (ha : 0 < a) (he : 0 < ε) (b : ℝ) :
    ∀ᶠ t : ℝ in atTop, log (a*t)+b ≤ ε*t := by
  filter_upwards [eventually_gt_atTop 0,
    eventually_ge_atTop ((log a-log (ε/2)+b)/(ε/2))] with t ht hh
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < ε/2*t)
  rw [Real.log_mul (by positivity) ht.ne'] at h
  rw [Real.log_mul ha.ne' ht.ne']
  linarith [(div_le_iff₀ (by positivity : 0 < ε/2)).mp hh]

lemma bill_le (hl : 0 < l) (hl' : l < 1) (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, 0 < ⌊c*t⌋₊ ∧ ∀ u : ℝ, 0 ≤ u →
      bill l u ⌊c*t⌋₊ ≤ 2*c*t*u+(3*log (1/l)*c^2+ε)*t^2 := by
  let h := log (1/l)
  have hh : 0 < h := Real.log_pos ((one_lt_div hl).mpr hl')
  have ht := sub_pos.mpr hl'
  let a := 8*sqrt 2*c/(1-l)
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [eventually_ge_atTop (1/c),log_small ha
    (by positivity : 0 < ε/(2*c)) (2*h)] with t ht' hs
  have h1 : 1 ≤ c*t := by linarith [(div_le_iff₀ hc).mp ht']
  have hp := (by positivity : 0 < 1/c).trans_le ht'
  let k := ⌊c*t⌋₊
  have hk : 0 < k := Nat.floor_pos.mpr h1
  have hK : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hu : (k:ℝ) ≤ c*t := Nat.floor_le (by positivity)
  have hb : 8*sqrt 2*k/(1-l) ≤ a*t := by
    unfold a
    rw [div_mul_eq_mul_div,mul_assoc _ c t]
    gcongr
  have hb' := Real.log_le_log (by positivity) hb
  refine ⟨hk,fun u hu' => ?_⟩
  let R := 2*u + 3*h*(c*t) + 2*h + 2*log (a*t)
  have hR : 0 ≤ R := by
    have h2 : 1 ≤ a*t := by
      refine le_trans ?_ hb
      rw [le_div_iff₀ ht]
      nlinarith [Real.one_le_sqrt.mpr (show (1:ℝ) ≤ 2 by norm_num)]
    have := Real.log_nonneg h2
    unfold R
    positivity
  have h3 : 2*u+3*h*k+2*h+2*log (8*sqrt 2*k/(1-l)) ≤ R := by
    unfold R
    linarith [mul_le_mul_of_nonneg_left hu hh.le]
  have h4 := mul_le_mul h3 (show (k:ℝ)-1 ≤ c*t by linarith) (by linarith) hR
  have h5 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*c*t)
  rw [show 2*c*t*(ε/(2*c)*t) = ε*t^2 by field_simp] at h5
  unfold R at h4
  change 2*h*k+((k:ℝ)-1)*(2*u+3*h*k+2*h+2*log (8*sqrt 2*k/(1-l))) ≤ _
  linarith only [h4,h5,mul_le_mul_of_nonneg_left hu hh.le]

def count (d t : ℝ) := ⌈d*t⌉₊+1

lemma count_suffices (hd : 0 < d) (ht : 0 < T) (hu : 0 ≤ u) {B : ℝ} (hb : 0 ≤ B)
    (hj : J ≤ 2*d*T*u+B*(d*T)^2) :
    J ≤ 2*count d T*u + (count d T:ℝ)*(count d T-1)*B := by
  have hh : d*T ≤ (count d T:ℝ)-1 := by simp [count,Nat.le_ceil]
  have h : d*T ≤ (count d T:ℝ) := by linarith
  refine hj.trans (add_le_add ?_ ?_)
  · rw [mul_assoc 2]
    gcongr
  rw [mul_comm B,sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul h hh (by positivity) (by positivity)) hb

lemma log_upper (hd : 0 < d) (he : 0 < ε) {B : ℝ} (hb : 1 < B) :
    ∀ᶠ t : ℝ in atTop, log (81*((count d t:ℝ)+1)*B^(count d t)) ≤ (d*log B+ε)*t := by
  filter_upwards [eventually_ge_atTop 1, log_small
    (by positivity : 0 < 81*(d+3)) he (2*log B)] with t ht hs
  have ht' : 0 < t := by linarith
  have hh : (count d t:ℝ) ≤ d*t+2 := by
    simp only [count,Nat.cast_add,Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ d*t)]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
  have h1 := Real.log_le_log (by positivity : 0 < 81*((count d t:ℝ)+1))
    (show 81*((count d t:ℝ)+1) ≤ 81*(d+3)*t by linarith)
  linarith only [h1,hs,mul_le_mul_of_nonneg_right hh (Real.log_pos hb).le]

end Moving

end SharpMetricCotype.Price
