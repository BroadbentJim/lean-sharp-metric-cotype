import SharpMetricCotype.Weight
/-! Bounded sign interpolation and its dual error estimate. -/
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

open Lower

def liftCost := Real.exp (1/2)

theorem liftCost_pos : 0 < liftCost := Real.exp_pos _

variable {k : ℕ}

theorem product_bound (a : Fin k → ℝ) (ha : ∑ i, (a i)^2 ≤ 1) (σ : Cube k) :
    |test a σ| ≤ liftCost := by
  apply (Complex.abs_im_le_norm _).trans
  rw [liftCost, norm_prod]
  have fac (i : Fin k) : ‖factor (a i) (σ i)‖ ≤ Real.exp (a i ^ 2/2) := by
    have he : ‖factor (a i) (σ i)‖ ^ 2 = 1 + a i ^ 2 := by
      cases h : σ i <;> simp [Complex.sq_norm, Complex.normSq_apply, factor, sign] <;> ring
    have hh : Real.exp (a i ^ 2/2) ^ 2 = Real.exp (a i ^ 2) := by
      rw [sq, ← Real.exp_add]; ring_nf
    nlinarith [Real.exp_pos (a i ^ 2/2), Real.add_one_le_exp (a i ^ 2)]
  have hs (s : Finset (Fin k)) :
      ∏ i ∈ s, ‖factor (a i) (σ i)‖ ≤ Real.exp ((∑ i ∈ s, a i ^ 2)/2) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi, sum_insert hi, add_div, Real.exp_add]
      exact mul_le_mul (fac i) ih (by positivity) (by positivity)
  exact (hs univ).trans (Real.exp_le_exp.mpr (by linarith))

variable {S : Type} [Fintype S]
def tv (μ : S → ℝ) := ∑ x, |μ x|

theorem tv_nn (μ : S → ℝ) : 0 ≤ tv μ := sum_nonneg fun _ _ => abs_nonneg _

theorem signed_pair (μ : Fin k → S → ℝ) (G : Cube k → S → ℝ) :
    (𝔼 σ, pair (rademacherSum μ σ) (G σ)) =
    ∑ i, pair (μ i) (fun x => 𝔼 σ, sign (σ i) * G σ x) := by
  have he (σ : Cube k) (x : S) : rademacherSum μ σ x = ∑ i, μ i x * sign (σ i) := by
    rw [rademacherSum, Finset.sum_apply]
    apply sum_congr rfl
    intro i _
    cases σ i <;> simp [sign]
  unfold pair
  simp only [he, sum_mul, expect_sum_comm, mul_assoc, mul_expect]
  rw [sum_comm]

theorem tv_pair {a : ℝ} (μ g : S → ℝ) (h : ∀ x, |g x| ≤ a) :
    pair μ g ≤ a * tv μ := by
  rw [tv, mul_sum]
  apply sum_le_sum
  intro x _
  refine (le_abs_self _).trans ?_
  rw [abs_mul, mul_comm a]
  exact mul_le_mul_of_nonneg_left (h x) (abs_nonneg _)

/-- Any Euclidean error budget at each point can be paid directly in variation. -/
theorem error_pair (μ e : Fin k → S → ℝ) {η : ℝ} (hp : 0 < η)
    (he : ∀ x, ∑ i, (e i x)^2 ≤ η^2) :
    ∑ i, pair (μ i) (e i) ≤
      (η * liftCost) * 𝔼 σ, tv (rademacherSum μ σ) := by
  let a (x : S) (i : Fin k) := e i x / η
  have ha (x : S) : ∑ i, (a x i)^2 ≤ 1 := by
    simp only [a, div_pow, ← sum_div]
    exact (div_le_one (by positivity)).mpr (he x)
  let G (σ : Cube k) (x : S) := η * test (a x) σ
  have hc (i : Fin k) : (fun x => 𝔼 σ, sign (σ i) * G σ x) = e i := by
    funext x
    simp only [G, mul_left_comm (sign _) η, ← mul_expect, coefficient, a]
    field_simp
  have h := signed_pair μ G
  simp_rw [hc] at h
  rw [← h, mul_expect]
  apply expect_le_expect
  intro σ _
  apply tv_pair
  intro x
  unfold G
  rw [abs_mul, abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left (product_bound _ (ha x) σ) hp.le

lemma tv_weight (μ : Fin k → S → ℝ) (t : Fin k → ℝ)
    (ht : ∑ i, (t i)^2 ≤ 1) :
    ∑ i, t i * tv (μ i) ≤ liftCost * 𝔼 σ, tv (rademacherSum μ σ) := by
  let e (i : Fin k) (x : S) := if μ i x < 0 then -t i else t i
  have he (x : S) : ∑ i, (e i x)^2 ≤ (1:ℝ)^2 := by
    simpa only [one_pow] using
      (show ∑ i, (e i x)^2 ≤ 1 from le_trans (sum_le_sum fun i _ =>
        show (e i x)^2 ≤ (t i)^2 by unfold e; split <;> simp) ht)
  have hh (i : Fin k) : pair (μ i) (e i) = t i * tv (μ i) := by
    rw [tv, mul_sum]
    apply sum_congr rfl
    intro x _
    unfold e
    split
    · rename_i h; rw [abs_of_neg h]; ring
    · rename_i h; rw [abs_of_nonneg (le_of_not_gt h),mul_comm]
  simpa only [hh, one_mul] using error_pair μ e zero_lt_one he

end SharpMetricCotype.Endpoint
