import SharpMetricCotype.Endpoint.Combine
noncomputable section
open Finset Enflo Real
open scoped BigOperators
namespace SharpMetricCotype.Transport
open Endpoint Lower

variable {n : ℕ}

lemma envelope {a t : ℝ} (ha : |a| ≤ t) (b : Bool) :
    ‖factor a b‖ ≤ Real.exp (t^2/2) := by
  have he : ‖factor a b‖ ^ 2 = 1 + a^2 := by
    cases b <;> simp [Complex.sq_norm, Complex.normSq_apply, factor, sign] <;> ring
  apply le_trans _ (Real.add_one_le_exp _)
  have h := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at h
  nlinarith [sq_nonneg (t^2/2), sq_nonneg t]

theorem prod_bounds (s : Finset (Fin n)) (a b t : Fin n → ℝ)
    (ha : ∀ i, |a i| ≤ t i) (hb : ∀ i, |b i| ≤ t i) (ε : Cube n) :
    ‖∏ i ∈ s, factor (a i) (ε i)‖ ≤ Real.exp (∑ i ∈ s, t i ^ 2 / 2) ∧
    ‖(∏ i ∈ s, factor (a i) (ε i)) - ∏ i ∈ s, factor (b i) (ε i)‖ ≤
      Real.exp (∑ i ∈ s, t i ^ 2 / 2) * ∑ i ∈ s, |a i - b i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [prod_insert hi, sum_insert hi, Real.exp_add]
    constructor
    · rw [norm_mul]
      exact mul_le_mul (envelope (ha i) _) ih.1 (norm_nonneg _) (by positivity)
    let A := ∏ j ∈ s, factor (a j) (ε j)
    let B := ∏ j ∈ s, factor (b j) (ε j)
    let x := factor (a i) (ε i)
    let y := factor (b i) (ε i)
    have h : x*A - y*B = (x-y)*A + y*(A-B) := by ring
    rw [h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have hxy : ‖x-y‖ ≤ Real.exp (t i ^ 2/2) * |a i-b i| := by
      rw [show ‖x-y‖ = _ from factor_diff (a i) (b i) (ε i)]
      exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp_iff.mpr (by positivity))
    refine (add_le_add (mul_le_mul hxy ih.1 (norm_nonneg _) (by positivity))
      (mul_le_mul (envelope (hb i) (ε i)) ih.2 (norm_nonneg _) (by positivity))).trans ?_
    exact le_of_eq (by ring)


lemma product_lip {a b t : Fin n → ℝ} (ht : ∑ i, t i ^ 2 = 1)
    (ha : ∀ i, |a i| ≤ t i) (hb : ∀ i, |b i| ≤ t i) (σ : Cube n) :
    |test a σ - test b σ| ≤ liftCost * ∑ i, |a i-b i| := by
  unfold test
  rw [← Complex.sub_im]
  exact (Complex.abs_im_le_norm _).trans (by
    simpa only [← sum_div,ht,liftCost] using (prod_bounds univ a b t ha hb σ).2)


end SharpMetricCotype.Transport
