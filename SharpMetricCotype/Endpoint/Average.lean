import SharpMetricCotype.Endpoint.GridLaw

/-! Averaging the readings against a channel. -/
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

namespace Observation
variable {Z Ω : Type} [Fintype Ω] (B : Observation Z Ω) (e : Ω → Z)

def smooth : (Z → ℝ) →ₗ[ℝ] (Z → ℝ) where
  toFun g x := ∑ w, B.root x w ^ 2 * g (e w)
  map_add' g f := by ext x; simp [mul_add,sum_add_distrib]
  map_smul' c g := by
    ext x
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma bound {g : Z → ℝ} {c : ℝ} (h : ∀ z, |g z| ≤ c) (x : Z) :
    |B.smooth e g x| ≤ c := by
  change |∑ w, B.root x w ^ 2 * g (e w)| ≤ _
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ w, B.root x w ^ 2 * c := by
      refine sum_le_sum fun w _ => ?_
      rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (h _) (sq_nonneg _)
    _ = _ := by rw [← sum_mul,unit,one_mul]

lemma near {g : Z → ℝ} {c : ℝ} (x : Z)
    (h : ∀ w, B.root x w ≠ 0 → |g x - g (e w)| ≤ c) :
    |g x - B.smooth e g x| ≤ c := by
  have he : g x - B.smooth e g x = ∑ w, B.root x w ^ 2 * (g x - g (e w)) := by
    simp [smooth,mul_sub,sum_sub_distrib,← sum_mul,unit]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ w, B.root x w ^ 2 * c := by
      refine sum_le_sum fun w _ => ?_
      by_cases hz : B.root x w = 0
      · simp [hz]
      rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (h w hz) (sq_nonneg _)
    _ = _ := by rw [← sum_mul,unit,one_mul]

lemma smooth_lip {g : Z → ℝ} {c : ℝ} (h : ∀ z, |g z| ≤ c) (x y : Z) :
    |B.smooth e g x - B.smooth e g y| ≤ 2 * size (B.root x - B.root y) * c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (h x)
  have hs : size (B.root x + B.root y) ≤ 2 := by
    apply size_le (by norm_num)
    calc
      _ ≤ ∑ w, (2 * (B.root x w ^ 2) + 2 * (B.root y w ^ 2)) := by
        refine sum_le_sum fun w _ => ?_
        simp only [Pi.add_apply]
        nlinarith only [sq_nonneg (B.root x w - B.root y w)]
      _ ≤ _ := by rw [sum_add_distrib,← mul_sum,← mul_sum,unit,unit];norm_num
  change |(∑ w, B.root x w ^ 2 * g (e w)) - ∑ w, B.root y w ^ 2 * g (e w)| ≤ _
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ (∑ w, |(B.root x - B.root y) w| * (B.root x + B.root y) w) * c := by
      rw [sum_mul]
      refine sum_le_sum fun w _ => ?_
      rw [← sub_mul,sq_sub_sq, abs_mul,abs_mul,abs_of_nonneg (add_nonneg (B.pos x w) (B.pos y w)),mul_comm (B.root x w + _)]
      exact mul_le_mul_of_nonneg_left (h _) (mul_nonneg (abs_nonneg _) (add_nonneg (B.pos _ _) (B.pos _ _)))
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hc
      refine (schwarz _ _).trans ?_
      rw [mul_comm 2]
      simp only [size,sq_abs] at *
      exact mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)

end Observation

end SharpMetricCotype.Endpoint
