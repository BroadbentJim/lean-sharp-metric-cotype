import SharpMetricCotype.Price.EvenVariance
import SharpMetricCotype.Price.Cotype
import SharpMetricCotype.Endpoint.Euclid

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Endpoint
variable {S I : Type} [Fintype S] [Fintype I] {k : ℕ}

theorem signed_at (μ : Fin k → S → ℝ) (x : S) (σ : Cube k) :
    rademacherSum μ σ x = rademacherSum (fun i => μ i x) σ := by
  rw [rademacherSum,Finset.sum_apply,rademacherSum]
  exact sum_congr rfl fun i _ => by cases σ i <;> simp

theorem point_sum (μ : Fin k → S → ℝ) :
    ∑ x, size (fun i => μ i x) ≤ Real.sqrt 2 * signed μ tv := by
  simp only [signed,tv,signed_at,expect_sum_comm,mul_sum]
  exact sum_le_sum fun _ _ => sharpKhintchine _

theorem tv_two (μ : Fin k → S → ℝ) :
    size (fun i => tv (μ i)) ≤ Real.sqrt 2 * signed μ tv := by
  refine (size_sum (fun x i => |μ i x|)).trans ?_
  simpa only [size,sq_abs] using point_sum μ

omit [Fintype S] in
theorem weight_two (μ : Fin k → S → ℝ) (t : Fin k → ℝ) (ht : ∑ i, t i ^ 2 = 1)
    (N : (S → ℝ) → ℝ) : weighted 2 t μ N ≤ size (fun i => N (μ i)) := by
  have h : size t = 1 := by simp [size,ht]
  simpa [weighted,h] using schwarz t (fun i => N (μ i))

theorem tv_weight_two (μ : Fin k → S → ℝ) (t : Fin k → ℝ) (ht : ∑ i, t i ^ 2 = 1) :
    weighted 2 t μ tv ≤ Real.sqrt 2 * signed μ tv :=
  (weight_two μ t ht tv).trans (tv_two μ)

theorem eu_mono {x y : I → ℝ} (hx : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ y i) :
    size x ≤ size y := by
  apply size_le (size_nn _)
  rw [size_sq]
  exact sum_le_sum fun i _ => pow_le_pow_left₀ (hx i) (h i) _

theorem eu_scale (x : I → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    size (fun i => a*x i) = a*size x := by
  simp only [size,mul_pow,← mul_sum,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha]

theorem eu_add (x y : I → ℝ) :
    size (fun i => x i+y i) ≤ size x + size y := by
  apply size_le (add_nonneg (size_nn _) (size_nn _))
  rw [add_sq,size_sq,size_sq]
  simp only [add_sq,sum_add_distrib,mul_assoc,← mul_sum]
  linarith [schwarz x y]

theorem eu_swap (x : I → S → ℝ) :
    size (fun i => size (x i)) = size (fun j => size (fun i => x i j)) := by
  unfold size
  simp_rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  rw [sum_comm]

theorem eu_expect (x : I → S → ℝ) :
    size (fun i => 𝔼 j, x i j) ≤ 𝔼 j, size (fun i => x i j) := by
  simp only [expect_eq_sum_div_card,div_eq_inv_mul]
  rw [eu_scale _ (by positivity)]
  exact mul_le_mul_of_nonneg_left (size_sum (fun j i => x i j)) (by positivity)

end SharpMetricCotype.Price
