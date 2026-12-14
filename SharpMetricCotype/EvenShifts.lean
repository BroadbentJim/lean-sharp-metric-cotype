module

public import SharpMetricCotype.Block

@[expose] public section

/-! The sign graph does not contain unit axial steps. Even coordinate
steps, with arbitrary magnitudes, can be paid for by pairs of sign steps. -/
noncomputable section
namespace SharpMetricCotype
open Finset Enflo
open scoped BigOperators

variable {X : Type*} [NormedAddCommGroup X] {n m : ℕ} [NeZero m] {q : ℝ}

theorem cost_sub (hq : 1 ≤ q) (f : Torus n m → X) (a b : Torus n m) :
    cost q f (a-b) ≤ (3:ℝ)^q * (cost q f a + cost q f b) := by
  have he := mean_shift b (fun x => ‖f (x + (a-b)) - f x‖ ^ q)
  have hn : 0 < q := by linarith
  unfold cost
  rw [← he, ← expect_add_distrib, mul_expect]
  apply expect_le_expect
  intro x _
  rw [add_assoc, add_sub_cancel]
  simpa only [sub_add_sub_cancel, add_zero, norm_zero, Real.zero_rpow hn.ne',
    norm_sub_rev (f x) (f (x+b))] using
    three_terms hn.le (f (x+a) - f x) (f x - f (x+b)) (0:X)

/-- Bound a displacement using a path with r edges. -/
theorem cost_path (hq : 1 ≤ q) (f : Torus n m → X)
    (p : ℕ → Torus n m) (h0 : p 0 = 0) (r : ℕ) :
    cost q f (p r) ≤ (r:ℝ)^(q-1) * ∑ i ∈ range r, cost q f (p (i+1)-p i) := by
  let v (x : Torus n m) (i : ℕ) := f (x + p (i+1)) - f (x + p i)
  have hp (x : Torus n m) :
      ‖f (x+p r) - f x‖^q ≤ (r:ℝ)^(q-1) * ∑ i ∈ range r, ‖v x i‖^q := by
    have hv : (∑ i ∈ range r, v x i) = f (x+p r) - f x := by
      simpa [v,h0] using sum_range_sub (fun i => f (x+p i)) r
    rw [← hv]
    refine (Real.rpow_le_rpow (norm_nonneg _) (norm_sum_le _ _) (by linarith : 0 ≤ q)).trans ?_
    simpa only [abs_norm, card_range] using
      Real.rpow_sum_le_const_mul_sum_rpow (range r) (fun i => ‖v x i‖) hq
  have he (i : ℕ) : (𝔼 x, ‖v x i‖^q) = cost q f (p (i+1)-p i) := by
    simpa only [v, cost, add_assoc, add_sub_cancel] using
      mean_shift (p i) (fun x => ‖f (x + (p (i+1)-p i)) - f x‖ ^ q)
  have hh := expect_le_expect (s := univ) fun x _ => hp x
  rw [← mul_expect, expect_sum_comm] at hh
  simp_rw [he] at hh
  exact hh

def evenStep (m : ℕ) (a : Fin n → ℕ) (ε : Cube n) : Torus n m :=
  fun i => if ε i then 2 * (a i : ZMod m) else -(2 * (a i : ZMod m))

def reverseOn (p : Fin n → Prop) [DecidablePred p] : Equiv.Perm (Cube n) where
  toFun ε i := if p i then !(ε i) else ε i
  invFun ε i := if p i then !(ε i) else ε i
  left_inv ε := by funext i; by_cases h : p i <;> simp [h]
  right_inv ε := by funext i; by_cases h : p i <;> simp [h]

def walk (m : ℕ) (a : Fin n → ℕ) (ε : Cube n) (l : ℕ) :=
  evenStep m (fun i => min l (a i)) ε

omit [NeZero m] in
theorem walk_diff (a : Fin n → ℕ) (ε : Cube n) (l : ℕ) :
    walk m a ε (l+1) - walk m a ε l =
      step m ε - step m (reverseOn (fun i => l < a i) ε) := by
  funext i
  by_cases h : l < a i
  · cases he : ε i <;>
      simp [walk, evenStep, step, reverseOn, h, he,
        min_eq_left h.le] <;> ring
  · have hl := le_of_not_gt h
    cases he : ε i <;>
      simp [walk, evenStep, step, reverseOn, h, he, min_eq_right hl,
        min_eq_right (show a i ≤ l+1 by omega)]

/-- Random displacement bound on page 3, with a relaxed numerical constant. -/
theorem even_cost (hq : 1 ≤ q) (f : Torus n m → X) (r : ℕ) (hr : 0 < r)
    (a : Fin n → ℕ) (ha : ∀ i, a i ≤ r) :
    (𝔼 ε, cost q f (evenStep m a ε)) ≤ (r:ℝ)^q * ((3:ℝ)^q * (short q f + short q f)) := by
  have hs (l : ℕ) :
      (𝔼 ε, cost q f (walk m a ε (l+1) - walk m a ε l)) ≤
        (3:ℝ)^q * (short q f + short q f) := by
    simp_rw [walk_diff]
    let e := reverseOn (fun i => l < a i)
    have ht := expect_le_expect (s := univ)
      (fun ε _ => cost_sub hq f (step m ε) (step m (e ε)))
    rw [← mul_expect, expect_add_distrib] at ht
    have hb : (𝔼 ε, cost q f (step m (e ε))) = short q f :=
      Fintype.expect_equiv e _ _ (fun _ => rfl)
    rw [hb] at ht
    exact ht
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
    ← Real.rpow_add_one (by positivity : (r:ℝ) ≠ 0), sub_add_cancel]

end SharpMetricCotype
