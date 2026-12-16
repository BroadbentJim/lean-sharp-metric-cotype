import SharpMetricCotype.Orbit
import SharpMetricCotype.Paths

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

/-- Use a path of length two, retaining the exact coefficient. -/
theorem sharpSub {X : Type*} [NormedAddCommGroup X] {m n : ℕ} [NeZero m]
    {q : ℝ} (hq : 1 ≤ q) (f : Torus n m → X) (a b : Torus n m) :
    cost q f (a-b) ≤ (2:ℝ)^(q-1) * (cost q f a + cost q f b) := by
  have h : cost q f (-b) = cost q f b := by
    have he := mean_shift b (fun x => ‖f (x + -b) - f x‖ ^ q)
    unfold cost
    rw [← he]
    apply expect_congr rfl
    intro x _
    rw [add_neg_cancel_right,norm_sub_rev]
  let p : ℕ → Torus n m := fun i => if i = 0 then 0 else if i = 1 then a else a-b
  simpa [p, sum_range_succ, sub_eq_add_neg, h] using
    cost_path hq f p (by simp [p]) 2

/-- Even displacements cost at most twice the largest half-displacement. -/
theorem sharpEven {X : Type*} [NormedAddCommGroup X] {m n : ℕ} [NeZero m]
    {q : ℝ} (hq : 1 ≤ q) (f : Torus n m → X) (r : ℕ) (hr : 0 < r)
    (a : Fin n → ℕ) (ha : ∀ i, a i ≤ r) :
    (𝔼 ε, cost q f (evenStep m a ε)) ≤ (2*(r:ℝ))^q * short q f := by
  have hs (l : ℕ) :
      (𝔼 ε, cost q f (walk m a ε (l+1) - walk m a ε l)) ≤
        (2:ℝ)^q * short q f := by
    simp_rw [walk_diff]
    let e := reverseOn (fun i => l < a i)
    have ht := expect_le_expect (s := univ)
      (fun ε _ => sharpSub hq f (step m ε) (step m (e ε)))
    rw [← mul_expect, expect_add_distrib] at ht
    have hb : (𝔼 ε, cost q f (step m (e ε))) = short q f :=
      Fintype.expect_equiv e _ _ (fun _ => rfl)
    rw [hb] at ht
    refine ht.trans_eq ?_
    change (2:ℝ)^(q-1) * (short q f + short q f) = _
    rw [← two_mul, ← mul_assoc, ← Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0), sub_add_cancel]
  have hp (ε : Cube n) := cost_path hq f (walk m a ε)
    (by funext i; simp [walk, evenStep]) r
  have h := expect_le_expect (s := univ) (fun ε _ => hp ε)
  have he (ε : Cube n) : walk m a ε r = evenStep m a ε := by
    unfold walk
    simp_rw [min_eq_right (ha _)]
  simp_rw [he] at h
  rw [← mul_expect, expect_sum_comm] at h
  apply h.trans
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s := range r) (fun i _ => hs i))
    (by positivity : 0 ≤ (r:ℝ)^(q-1))).trans
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc,
    ← Real.rpow_add_one (by positivity : (r:ℝ) ≠ 0), sub_add_cancel,
    Real.mul_rpow (by norm_num) (by positivity)]
  exact le_of_eq (by ring)

end SharpMetricCotype.Price
