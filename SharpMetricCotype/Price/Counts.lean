import SharpMetricCotype.Price.Lens

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Endpoint

namespace Two
variable {l β r : ℝ} {K j : ℕ}

def eps (l β : ℝ) (K j : ℕ) := (1-l)*β / (K*l^j)

def count (l β r : ℝ) (K : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => ⌈(count l β r K j : ℝ) * (8*r/eps l β K j)^2⌉₊

def charge (l β : ℝ) (K j : ℕ) :=
  if j+1 < K then Real.sqrt 2 * eps l β K j else 0

lemma eps_pos (hl : 0 < l) (hu : l < 1) (hb : 0 < β) (hk : 0 < K) (j : ℕ) :
    0 < eps l β K j := by
  have := sub_pos.mpr hu
  unfold eps; positivity

lemma count_one (hl : 0 < l) (hu : l < 1) (hb : 0 < β) (hr : 1 ≤ r)
    (hk : 0 < K) (j : ℕ) : 0 < count l β r K j := by
  induction j with
  | zero => exact Nat.zero_lt_one
  | succ j ih =>
    have := eps_pos hl hu hb hk j
    rw [count]
    positivity

lemma count_step (hl : 0 < l) (hu : l < 1) (hb : 0 < β) (hr : 1 ≤ r)
    (hk : 0 < K) (j : ℕ) :
    8*r*Real.sqrt ((count l β r K j : ℝ)/count l β r K (j+1)) ≤ eps l β K j := by
  have he := eps_pos hl hu hb hk j
  have ht := count_one hl hu hb hr hk (j+1)
  have hh : (count l β r K j : ℝ) * (8*r/eps l β K j)^2 ≤ count l β r K (j+1) := by
    rw [count]; exact Nat.le_ceil _
  apply le_of_sq_le_sq _ he.le
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp at hh ⊢
  linarith

lemma count_mono (hl : 0 < l) (hu : l < 1) (hb : 0 < β) (hr : 1 ≤ r)
    (hk : 0 < K) (hb' : β ≤ l^K) {i j : ℕ} (hij : i ≤ j) (hj : j < K) :
    count l β r K i ≤ count l β r K j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have he := eps_pos hl hu hb hk j
    have h : eps l β K j ≤ 1 := by
      rw [eps,div_le_iff₀ (by positivity),one_mul]
      have hK : (1:ℝ) ≤ K := by exact_mod_cast hk
      exact (mul_le_of_le_one_left hb.le (by linarith : 1-l ≤ 1)).trans
        (hb'.trans ((pow_le_pow_of_le_one hl.le hu.le (by omega : j ≤ K)).trans
          (le_mul_of_one_le_left (by positivity) hK)))
    refine (ih (by omega)).trans ?_
    rw [count]
    apply Nat.cast_le (α:=ℝ) |>.mp
    refine le_trans ?_ (Nat.le_ceil _)
    exact le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ ((one_le_div he).mpr (by linarith)))

lemma charges {C : ℝ} (hl : 0 < l) (hu : l < 1) (hb : 0 < β) (hk : 0 < K)
    (hc : Real.sqrt 2 = C*l) :
    (∑ i ∈ range K, l^i * charge l β K i) + β*Real.sqrt 2 ≤ C*β := by
  have h (i : ℕ) : l^i * charge l β K i ≤ Real.sqrt 2*(1-l)*β/K := by
    have := sub_pos.mpr hu
    unfold charge
    split
    · unfold eps
      exact le_of_eq (by field_simp)
    · rw [mul_zero]; positivity
  have hh := sum_le_sum (s:=range K) fun i _ => h i
  rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity : (K:ℝ) ≠ 0)] at hh
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left (hc ▸ Real.sqrt_nonneg 2) hl
  rw [hc] at hh ⊢
  linarith only [hh,mul_nonneg (mul_nonneg hC hb.le) (sq_nonneg (1-l))]

end Two

end SharpMetricCotype.Price
