import SharpMetricCotype.Endpoint.Combine

/-! At two we can stop as soon as the Lipschitz bound becomes expensive.
The final level is paid in variation. -/
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

open Lower

variable {S : Type} [Fintype S] {η r L : ℝ} {T : ℕ}

lemma tv_delta (x y : S) : tv (delta x - delta y) ≤ 2 := by
  have h : tv (delta x) = 1 := by
    simp only [tv,delta,apply_ite abs,abs_zero,abs_one]
    exact delta_sum x
  have g : tv (-delta y) = 1 := by
    simp only [tv,delta,Pi.neg_apply,abs_neg,apply_ite abs,abs_zero,abs_one]
    exact delta_sum y
  rw [sub_eq_add_neg]
  exact (tv_add _ _).trans (by rw [h,g]; norm_num)

def TwoLift (F H : Tests S) (η : ℝ) : Prop :=
  ∀ (k : ℕ) (t : Fin k → ℝ), (∀ i, 0 ≤ t i) → ∑ i, t i ^ 2 = 1 →
  ∀ f : Fin k → S → ℝ, (∀ i, F.ok (f i)) →
    ∃ G : Cube k → S → ℝ, (∀ σ, H.ok (G σ)) ∧
      ∀ x, ∑ i, (t i * f i x - liftCost * coeff G i x)^2 ≤ (6*η)^2

lemma at_two_budget (hη : 0 < η) (hr : 0 < r) (hr' : r ≤ 3/4) (T : ℕ) :
    let w := 100 * (η + r^T)
    liftCost * (w + r^T * 1) + 6*η*liftCost/(1-r) ≤ liftCost/r*w := by
  have hC := liftCost_pos
  intro w
  have hi : 1/(1-r) ≤ 4 := (div_le_iff₀ (by linarith : 0 < 1-r)).mpr (by linarith)
  have hl : 4/3 ≤ 1/r := (le_div_iff₀ hr).mpr (by linarith)
  calc
    _ ≤ liftCost * (w + r^T * 1) + 6*η*liftCost * 4 := by
      rw [div_eq_mul_one_div (6*η*liftCost)]
      gcongr
    _ ≤ liftCost * (4/3) * w := by
      unfold w
      nlinarith only [mul_pos hη hC, mul_pos (pow_pos hr T) hC]
    _ ≤ liftCost * (1/r) * w := by unfold w; gcongr
    _ = _ := by ring

theorem two_piece {n m : ℕ} [NeZero m]
    (F : ℕ → Tests (Torus n m)) (hη : 0 < η) (hr : 0 < r) (hr' : r ≤ 3/4)
    (hL : 0 ≤ L) (hlift : ∀ j < T, TwoLift (F j) (F (j+1)) η)
    (far : ∀ x j, ∃ f, (F 0).ok f ∧ 1 ≤ f x - f (x + axis m j))
    (near : ∀ x u j, j < T → ∀ f, (F j).ok f →
      f (x + ternary m u) - f x ≤ L) :
    Nonempty (Piece n m 2 (liftCost/r) (202*(η+r^T) + 4*L)) := by
  let w := 100 * (η + r^T)
  let N := fun j => (F j).gauge
  have hh : Seminorms N := ⟨fun i => (F i).nonneg, fun i => (F i).add, fun i => (F i).smul⟩
  have hw : 0 < w := by unfold w; positivity
  have hc := liftCost_pos
  have hr1 : r < 1 := by linarith
  refine build_piece (T := T) N hh hw hr 1 zero_le_one ?_ ?_ ?_
  · intro k v
    refine hierarchy N le_rfl hr hr1 hw.le hc.le zero_le_one
      (show 0 ≤ 6*η*liftCost by positivity) (by positivity) le_rfl hh.nn ?_
      (at_two_budget hη hr hr' T) (by simp) ?_ v
    · intro μ; rw [one_mul]; exact (F T).upper _
    intro t ht hts μ i hi
    simpa only [zero_mul,add_zero] using combine_two (by positivity : 0 < 6*η) ht μ
      (hlift i hi k t ht hts)
  · intro x j
    obtain ⟨f,hf,h1⟩ := far x j
    have h : 1 ≤ N 0 (delta (x+axis m j) - delta x) := by
      apply le_trans _ ((F 0).delta_ge ((F 0).neg hf))
      simp only [Pi.neg_apply]
      linarith
    rw [one_mul]
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hw.le (tv_nn _)))
    refine le_trans ?_ (one_level hr.le (Nat.zero_le T) (fun i => hh.nn i _))
    simpa using h
  intro x u
  let ν := delta (x+ternary m u) - delta x
  have hv : tv ν ≤ 2 := tv_delta _ _
  have ht : N T ν ≤ 2 := ((F T).upper ν).trans hv
  have hs : ∑ j ∈ range T, r^j * N j ν ≤ 4 * L := by
    calc
      _ ≤ ∑ j ∈ range T, r^j * L := by
        refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr.le j)
        exact (F j).delta_le (near x u j (mem_range.mp hj))
      _ ≤ _ := by
        rw [← sum_mul]
        refine mul_le_mul_of_nonneg_right ((geom hr hr1 _).trans ?_) hL
        rw [div_le_iff₀ (by linarith : 0 < 1-r)]
        linarith
  rw [one_mul]
  change w * tv ν + (∑ i ∈ range (T+1), r^i * N i ν) ≤ _
  rw [sum_range_succ]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hv hw.le)
    (add_le_add hs (mul_le_mul_of_nonneg_left ht (pow_nonneg hr.le _)))) ?_
  unfold w
  linarith

end SharpMetricCotype.Endpoint
