import SharpMetricCotype.Endpoint.Levels

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

/-- A finite prefix with the terminal reading repeated forever. -/
def pool (r : ℝ) (K : ℕ) (V : ℕ → ℝ) :=
  (∑ i ∈ range K, r^i * V i) + r^K / (1-r) * V K

lemma pool_shift {r : ℝ} (hr : r < 1) (K : ℕ) (V : ℕ → ℝ) :
    r * ((∑ i ∈ range K, r^i * V (i+1)) + r^K / (1-r) * V K) =
      pool r K V - V 0 := by
  have h : r * (∑ i ∈ range K, r^i * V (i+1)) =
      (∑ i ∈ range K, r^i * V i) + r^K * V K - V 0 := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ, sum_range_succ, mul_add, ih, pow_succ]
      ring
  rw [mul_add,h,pool]
  field_simp [sub_ne_zero.mpr hr.ne']
  ring

/-- One inequality for both lower bounds. All input errors are already
    expressed as multiples of the expected auxiliary norm W. -/
theorem pool_budget {r A C w Uaux W : ℝ} {K : ℕ} {U V err : ℕ → ℝ}
    (hr : 0 < r) (hr' : r < 1) (hC : 0 ≤ C) (hA : A = C*r)
    (hw : 0 ≤ w) (hW : 0 ≤ W) (hV : 0 ≤ V 0)
    (aux : Uaux ≤ A * W) (last : U K ≤ A * V K)
    (step : ∀ i < K, U i ≤ A * V (i+1) + err i * W)
    (budget : (∑ i ∈ range K, r^i * err i) + w * A ≤ C * w) :
    pool r K U + w * Uaux ≤ C * (pool r K V + w * W) := by
  have h := sum_le_sum (s := range K) fun i hi =>
    mul_le_mul_of_nonneg_left (step i (mem_range.mp hi)) (pow_nonneg hr.le i)
  simp_rw [mul_add, ← mul_assoc, mul_comm _ A, mul_assoc A] at h
  rw [sum_add_distrib, ← mul_sum, ← sum_mul] at h
  unfold pool at *
  refine (add_le_add (add_le_add h (mul_le_mul_of_nonneg_left last
    (by have := sub_pos.mpr hr'; positivity : 0 ≤ r^K / (1-r))))
      (mul_le_mul_of_nonneg_left aux hw)).trans ?_
  have he := congrArg (fun x : ℝ => C*x) (pool_shift hr' K V)
  dsimp only [pool] at he
  rw [hA] at budget ⊢
  linarith only [he, mul_le_mul_of_nonneg_right budget hW, mul_nonneg hC hV]


lemma prefix_weight (r : ℝ) (K : ℕ) :
    (∑ i ∈ range K, r^i) * (1-r) = 1-r^K := by
  induction K with
  | zero => simp
  | succ K ih => rw [sum_range_succ,add_mul,ih,pow_succ];ring

/-- Every normalised half-turn is detected at every level, including K. -/
theorem long_budget {r β : ℝ} {K : ℕ} {P : ℕ → ℝ} {V : ℝ}
    (hr : 0 < r) (hr' : r < 1) (hb : 0 ≤ β) (hv : 0 ≤ V)
    (far : ∀ i ≤ K, 1 ≤ P i) :
    1 ≤ (1-r) * (pool r K P + β * V) := by
  have h : (∑ i ∈ range K, r^i) ≤ ∑ i ∈ range K, r^i * P i :=
    sum_le_sum fun i hi => le_mul_of_one_le_right (pow_nonneg hr.le i)
      (far i (mem_range.mp hi).le)
  have hp := sub_pos.mpr hr'
  have hs := mul_le_mul_of_nonneg_right h hp.le
  rw [prefix_weight] at hs
  rw [mul_comm,pool,add_mul,add_mul,div_mul_eq_mul_div,div_mul_cancel₀ _ hp.ne']
  linarith only [hs,le_mul_of_one_le_right (pow_nonneg hr.le K) (far K le_rfl),
    mul_nonneg (mul_nonneg hb hv) hp.le]

/-- Bounds are applied to the difference of point masses divided by √2.
    The final factor 1-r normalises the total weight of the readings. -/
theorem short_budget {r β : ℝ} {K : ℕ} {P : ℕ → ℝ} {V : ℝ}
    (hr : 0 < r) (hr' : r < 1) (hb : 0 ≤ β)
    (sparse : ∀ i < K, P i ≤ 4*β) (full : r^K * P K ≤ 5*β) (tv : V ≤ 2) :
    (1-r) * (pool r K P + β * V) ≤ 11*β := by
  have h := sum_le_sum (s := range K) fun i hi =>
    mul_le_mul_of_nonneg_left (sparse i (mem_range.mp hi)) (pow_nonneg hr.le i)
  rw [← sum_mul] at h
  have hp := sub_pos.mpr hr'
  rw [mul_comm,pool,add_mul,add_mul,div_mul_eq_mul_div,div_mul_cancel₀ _ hp.ne']
  have hs := mul_le_mul_of_nonneg_right h hp.le
  rw [mul_right_comm (∑ i ∈ range K, r^i),prefix_weight r] at hs
  have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left tv hb) hp.le
  linarith only [hs,full,hv,mul_nonneg hb hr.le,mul_nonneg (pow_nonneg hr.le K) hb]

end SharpMetricCotype.Price
