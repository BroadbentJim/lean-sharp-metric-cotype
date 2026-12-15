import SharpMetricCotype.Endpoint.Signs

/-! A finite hierarchy with a terminal variation estimate. -/
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

open Lower

def series (r : ℝ) (T : ℕ) (V : ℕ → ℝ) := ∑ t ∈ range (T+1), r^t * V t

lemma series_nn {r : ℝ} (hr : 0 ≤ r) (T : ℕ) {V : ℕ → ℝ}
    (hV : ∀ t, 0 ≤ V t) : 0 ≤ series r T V :=
  sum_nonneg fun i _ => mul_nonneg (pow_nonneg hr _) (hV i)

lemma one_level {r : ℝ} (hr : 0 ≤ r) {T j : ℕ} (hj : j ≤ T)
    {V : ℕ → ℝ} (hV : ∀ t, 0 ≤ V t) : r^j * V j ≤ series r T V :=
  single_le_sum (f := fun i => r^i * V i)
    (fun i _ => mul_nonneg (pow_nonneg hr _) (hV i)) (mem_range.mpr (Nat.lt_succ_of_le hj))

lemma geom {r : ℝ} (hr : 0 < r) (hr' : r < 1) (T : ℕ) :
    ∑ i ∈ range T, r^i ≤ 1 / (1-r) := by
  have h : (∑ i ∈ range T, r^i) * (1-r) = 1-r^T := by
    induction T with
    | zero => simp
    | succ n ih => rw [sum_range_succ, add_mul, ih, pow_succ]; ring
  rw [le_div_iff₀ (by linarith : 0 < 1-r), h]
  linarith [pow_pos hr T]

theorem sum_levels {T : ℕ} {r A C b d w B W : ℝ} {U V : ℕ → ℝ}
    (hr : 0 < r) (hr' : r < 1) (ha : 0 ≤ A) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hW : 0 ≤ W) (hV : ∀ t, 0 ≤ V t)
    (budget₁ : liftCost * (w + r^T * B) + b/(1-r) ≤ C*w)
    (budget₂ : A/r + d/(1-r) ≤ C)
    (last : U T ≤ B * (liftCost * W))
    (step : ∀ t < T, U t ≤ A * V (t+1) + (b*W + d*series r T V)) :
    w * (liftCost * W) + series r T U ≤ C * (w * W + series r T V) := by
  let R := series r T V
  have hR : 0 ≤ R := series_nn hr.le T hV
  let err := b*W + d*R
  have he : 0 ≤ err := by unfold err; positivity
  have hs : ∑ t ∈ range T, r^t * U t ≤
      A/r * R + 1/(1-r)*err := by
    calc
      _ ≤ ∑ t ∈ range T, (A/r * (r^(t+1)*V (t+1)) + r^t*err) := by
        refine sum_le_sum fun i hi => ?_
        refine (mul_le_mul_of_nonneg_left (step i (mem_range.mp hi))
          (pow_nonneg hr.le i)).trans_eq ?_
        change r^i * (A * V (i+1) + err) = _
        rw [pow_succ]
        field_simp
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← sum_mul]
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (mul_le_mul_of_nonneg_right (geom hr hr' T) he)
        unfold R series
        rw [sum_range_succ']
        exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg hr.le _) (hV 0))
  have hlast := mul_le_mul_of_nonneg_left last (pow_nonneg hr.le T)
  change _ + (∑ i ∈ range (T+1), r^i * U i) ≤ C * (w * W + R)
  rw [sum_range_succ]
  refine (add_le_add le_rfl (add_le_add hs hlast)).trans ?_
  calc
    _ = (liftCost * (w + r^T * B) + b/(1-r))*W + (A/r + d/(1-r))*R := by
      unfold err; ring
    _ ≤ C*w*W + C*R := add_le_add (mul_le_mul_of_nonneg_right budget₁ hW)
      (mul_le_mul_of_nonneg_right budget₂ hR)
    _ = _ := by ring


variable {S : Type} [Fintype S] {k : ℕ}

def totalNorm (w r : ℝ) (T : ℕ) (N : ℕ → (S → ℝ) → ℝ) (μ : S → ℝ) :=
  w * tv μ + series r T (fun i => N i μ)

def weighted (q : ℝ) (t : Fin k → ℝ) (μ : Fin k → S → ℝ) (N : (S → ℝ) → ℝ) :=
  ∑ i, t i ^ (1+(1-2/q)) * N (μ i)

def signed (μ : Fin k → S → ℝ) (N : (S → ℝ) → ℝ) :=
  𝔼 σ, N (rademacherSum μ σ)

lemma signed_total (μ : Fin k → S → ℝ) (w r : ℝ) (T : ℕ)
    (N : ℕ → (S → ℝ) → ℝ) :
    signed μ (totalNorm w r T N) =
      w * signed μ tv + series r T (fun i => signed μ (N i)) := by
  simp only [signed,totalNorm,series, expect_add_distrib,expect_sum_comm, mul_expect]

lemma weighted_total (q : ℝ) (t : Fin k → ℝ) (μ : Fin k → S → ℝ) (w r : ℝ)
    (T : ℕ) (N : ℕ → (S → ℝ) → ℝ) :
    weighted q t μ (totalNorm w r T N) =
      w * weighted q t μ tv + series r T (fun i => weighted q t μ (N i)) := by
  simp only [weighted,totalNorm,series,mul_add,mul_sum,sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun i _ => by ring
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

lemma weighted_tv {q : ℝ} (hq : 2 ≤ q) {t : Fin k → ℝ} (ht : ∀ i, 0 ≤ t i)
    (hts : ∑ i, t i ^ 2 = 1) (μ : Fin k → S → ℝ) :
    weighted q t μ tv ≤ liftCost * signed μ tv := by
  refine le_trans ?_ (tv_weight μ t hts.le)
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (tv_nn _)
  have hi : t i ^ 2 ≤ 1 := by
    rw [← hts]
    exact single_le_sum (f := fun i => t i ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
  have hp : 2/q ≤ 1 := (div_le_one (by linarith : 0 < q)).mpr hq
  rcases (ht i).eq_or_lt with h|h
  · rw [← h, Real.zero_rpow (by linarith : 1+(1-2/q) ≠ 0)]
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge h
    (by nlinarith : t i ≤ 1) (show 1 ≤ 1+(1-2/q) by linarith)

theorem hierarchy {q r w A B b C d : ℝ} {T : ℕ} (N : ℕ → (S → ℝ) → ℝ)
    (hq : 2 ≤ q) (hr : 0 < r) (hr' : r < 1) (hw : 0 ≤ w)
    (ha : 0 ≤ A) (hB : 0 ≤ B) (hb : 0 ≤ b) (hc : 0 ≤ C) (hd : 0 ≤ d)
    (hn : ∀ i μ, 0 ≤ N i μ) (terminal : ∀ μ, N T μ ≤ B * tv μ)
    (budget₁ : liftCost * (w + r^T * B) + b/(1-r) ≤ C*w)
    (budget₂ : A/r + d/(1-r) ≤ C)
    (step : ∀ (t : Fin k → ℝ), (∀ i, 0 ≤ t i) → ∑ i, t i ^ 2 = 1 →
      ∀ (μ : Fin k → S → ℝ) i, i < T →
        weighted q t μ (N i) ≤ A * signed μ (N (i+1)) +
          (b * signed μ tv + d * series r T (fun i => signed μ (N i))))
    (μ : Fin k → S → ℝ) :
    (∑ i, totalNorm w r T N (μ i) ^ q) ^ (1/q) ≤ C * signed μ (totalNorm w r T N) := by
  have n0 (ν : S → ℝ) : 0 ≤ totalNorm w r T N ν :=
    add_nonneg (mul_nonneg hw (tv_nn _)) (series_nn hr.le T (fun i => hn i ν))
  apply weighted_dual_ge_two hq _ (fun i => n0 _)
    (mul_nonneg hc (expect_nonneg fun _ _ => n0 _))
  intro t ht hts
  change weighted q t μ (totalNorm w r T N) ≤ C * signed μ (totalNorm w r T N)
  rw [weighted_total,signed_total]
  refine (add_le_add (mul_le_mul_of_nonneg_left (weighted_tv hq ht hts μ) hw) le_rfl).trans ?_
  refine sum_levels (U := fun i => weighted q t μ (N i)) (V := fun i => signed μ (N i)) hr hr' ha hb hd (expect_nonneg fun _ _ => tv_nn _)
    (fun i => expect_nonneg fun _ _ => hn i _) budget₁ budget₂ ?_ (step t ht hts μ)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weighted_tv hq ht hts μ) hB)
  unfold weighted
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (terminal _) (Real.rpow_nonneg (ht i) _)

end SharpMetricCotype.Endpoint
