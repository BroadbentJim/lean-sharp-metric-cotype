import SharpMetricCotype.Endpoint.Observation

/-! The common envelope and bounded product, including zero envelopes. -/
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

open Lower Observation
variable {k : ℕ} {Ω Z : Type} [Fintype Ω]

def pooled (t : Fin k → ℝ) (a : Fin k → Ω → ℝ) (w : Ω) :=
  size fun i => t i * a i w

lemma pooled_env {t : Fin k → ℝ} {a : Fin k → Ω → ℝ}
    (ht : ∑ i, t i ^ 2 = 1) (ha : ∀ i, Envelope (a i)) :
    Envelope (pooled t a) := by
  refine ⟨fun w => size_nn _,?_⟩
  simp only [pooled,size_sq,mul_pow]
  rw [sum_comm,← ht]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (sq_nonneg _) (ha i).small

def prodLift (t : Fin k → ℝ) (a : Fin k → Ω → ℝ) (F : Fin k → Ω → Z → ℝ)
    (σ : Cube k) (w : Ω) (z : Z) :=
  pooled t a w / liftCost * test (fun i => t i * F i w z / pooled t a w) σ

variable {a : Fin k → Ω → ℝ} {F : Fin k → Ω → Z → ℝ}

omit [Fintype Ω] in
lemma prodLift_bound (t : Fin k → ℝ) (hf : ∀ i w z, |F i w z| ≤ a i w)
    (σ : Cube k) (w : Ω) (z : Z) : |prodLift t a F σ w z| ≤ pooled t a w := by
  have hp := liftCost_pos
  have h : 0 ≤ pooled t a w := size_nn _
  rcases h.eq_or_lt with h|h
  · simp [prodLift,← h]
  have hb : ∑ i, (t i * F i w z / pooled t a w)^2 ≤ 1 := by
    simp only [div_pow,← sum_div]
    rw [div_le_one (by positivity),pooled,size_sq]
    refine sum_le_sum fun i _ => ?_
    rw [mul_pow,mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf i w z) 2
  rw [prodLift,abs_mul,abs_of_pos (by positivity : 0 < pooled t a w / liftCost)]
  exact (mul_le_mul_of_nonneg_left (product_bound _ hb σ) (by positivity)).trans_eq
    (div_mul_cancel₀ _ hp.ne')

omit [Fintype Ω] in
lemma prodLift_recover (t : Fin k → ℝ) (hf : ∀ i w z, |F i w z| ≤ a i w)
    (i : Fin k) (w : Ω) (z : Z) :
    liftCost * (𝔼 σ, sign (σ i) * prodLift t a F σ w z) = t i * F i w z := by
  have hp := liftCost_pos
  simp only [prodLift, mul_left_comm (sign _) (pooled t a w / liftCost), ← mul_expect,
    coefficient]
  by_cases h : pooled t a w = 0
  · have h' : |t i * F i w z| ≤ pooled t a w := by
      apply le_trans _ (size_coord (fun j => t j * a j w) i)
      rw [abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left ((hf i w z).trans (le_abs_self _)) (abs_nonneg _)
    rw [h] at h'
    simp [h,abs_nonpos_iff.mp h']
  field_simp

lemma commute_coeff (T : (Z → ℝ) →ₗ[ℝ] (Z → ℝ)) (G : Cube k → Z → ℝ)
    (i : Fin k) (z : Z) :
    (𝔼 σ, sign (σ i) * T (G σ) z) = T (fun y => 𝔼 σ, sign (σ i) * G σ y) z := by
  have h (G : Cube k → Z → ℝ) :
      (fun y => 𝔼 σ, sign (σ i) * G σ y) =
      (Fintype.card (Cube k) : ℝ)⁻¹ • ∑ σ, sign (σ i) • G σ := by
    ext y
    simp [expect_eq_sum_div_card,Finset.sum_apply,div_eq_inv_mul]
  rw [h,map_smul,map_sum]
  simp [expect_eq_sum_div_card,Finset.sum_apply,div_eq_inv_mul]

end SharpMetricCotype.Endpoint
