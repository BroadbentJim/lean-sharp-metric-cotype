import SharpMetricCotype.Price.Walk

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Endpoint Bits Lower
namespace Two
open Square
variable {n b K : ℕ} [NeZero b] {r l β : ℝ}

def diff (u v : Torus n (4*b)) := (Real.sqrt 2)⁻¹ • (delta u - delta v)

theorem far_read (hr : 1 ≤ r) (x : Torus n (4*b)) (j : Fin n) {s : ℕ} (hs : 1 ≤ s) :
    1 ≤ reading hr walk s (diff (x+axis (4*b) j) x) := by
  obtain ⟨i,hi⟩ := far_walk x j
  rw [diff,(read_seminorms hr walk).smul,abs_of_pos (by positivity),
    ← div_eq_inv_mul,one_le_div (by positivity)]
  exact far hr walk _ _ hs hi

variable (x : Torus n (4*b)) (u : Fin n → Option Bool)

theorem near_read (hr : 1 ≤ r) {s : ℕ} :
    reading hr walk s (diff (x+ternary (4*b) u) x) ≤
    (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * Real.sqrt n / b / r + 4*(Real.sqrt s / b)) := by
  rw [diff,(read_seminorms hr walk).smul,abs_of_pos (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (near hr walk _ _ (by positivity) ?_) (add_le_add_left
    (div_le_div_of_nonneg_right (near_all x u) (by positivity)) _)
  intro T ht
  exact mul_le_mul_of_nonneg_left ((near_walk x u T).trans
    (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast ht)) (by positivity)))
      (by norm_num)

theorem sparse_read (hr : 1 ≤ r) {s : ℕ} (hs : (s:ℝ)*r^2 ≤ n) :
    reading hr walk s (diff (x+ternary (4*b) u) x) ≤ 4*(Real.sqrt n / b / r) := by
  have h : Real.sqrt s / b ≤ Real.sqrt n / b / r := by
    have hh := Real.sqrt_le_sqrt hs
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at hh
    rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hh (by positivity)
  refine (near_read x u hr).trans ?_
  rw [← div_eq_inv_mul,div_le_iff₀ (by positivity),mul_div_assoc,mul_div_assoc]
  have hw : 4 ≤ 3*Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg (2:ℝ)]
  linarith only [h,mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ Real.sqrt n / b / r)]

theorem full_read (hr : 1 ≤ r) :
    reading hr walk (Fintype.card (Idx n)) (diff (x+ternary (4*b) u) x) ≤
      5*(Real.sqrt n / b) := by
  refine (near_read x u hr).trans ?_
  rw [← div_eq_inv_mul,div_le_iff₀ (by positivity)]
  have h := div_le_self (by positivity : 0 ≤ Real.sqrt 2 * Real.sqrt n / b) hr
  rw [show Real.sqrt (Fintype.card (Idx n)) = Real.sqrt 2 * Real.sqrt n by
    simp [Idx,mul_comm (n:ℝ) 2,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]]
  simp only [mul_div_assoc] at h ⊢
  linarith

end Two

end SharpMetricCotype.Price
