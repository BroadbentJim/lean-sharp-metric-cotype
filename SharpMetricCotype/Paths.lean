module

public import SharpMetricCotype.Basic

@[expose] public section

/-! Exact path estimates. No averaging on a continuous torus is needed here. -/
noncomputable section
namespace SharpMetricCotype
open Finset Enflo
open scoped BigOperators
variable {X : Type*} [NormedAddCommGroup X] {n m : ℕ} [NeZero m] {q : ℝ}

theorem path_cost (hq : 1 ≤ q) (f : Torus n m → X) (v : Torus n m)
    (r : ℕ) (hr : 0 < r) :
    cost q f (r • v) ≤ (r : ℝ) ^ q * cost q f v := by
  let d (x : Torus n m) (i : ℕ) := f (x + (i+1) • v) - f (x + i • v)
  have hd (x : Torus n m) :
      ‖f (x + r • v) - f x‖ ^ q ≤
        (r : ℝ) ^ (q-1) * ∑ i ∈ range r, ‖d x i‖ ^ q := by
    have he : (∑ i ∈ range r, d x i) = f (x + r • v) - f x := by
      simpa [d] using sum_range_sub (fun i : ℕ => f (x + i • v)) r
    rw [← he]
    refine (Real.rpow_le_rpow (norm_nonneg _) (norm_sum_le _ _) (by linarith : 0 ≤ q)).trans ?_
    simpa only [abs_norm, card_range] using
      Real.rpow_sum_le_const_mul_sum_rpow (range r) (fun i => ‖d x i‖) hq
  have hs (i : ℕ) : (𝔼 x, ‖d x i‖ ^ q) = cost q f v := by
    simpa only [d, add_smul, one_smul, add_assoc, cost] using
      mean_shift (i • v) (fun x => ‖f (x + v) - f x‖ ^ q)
  calc
    _ ≤ 𝔼 x, (r : ℝ) ^ (q-1) * ∑ i ∈ range r, ‖d x i‖ ^ q :=
      expect_le_expect fun x _ => hd x
    _ = _ := by
      rw [← mul_expect, expect_sum_comm]
      simp only [hs, sum_const, card_range, nsmul_eq_mul]
      rw [← mul_assoc, ← Real.rpow_add_one (by positivity : (r : ℝ) ≠ 0), sub_add_cancel]

theorem base (hq : 1 ≤ q) (hm : 2 ∣ m) : Admissible X q 1 m 1 := by
  intro f
  have he : m / 2 + m / 2 = m := by omega
  have ha : -((m / 2 : ℕ) : ZMod m) = ((m / 2 : ℕ) : ZMod m) := by
    apply neg_eq_iff_add_eq_zero.mpr
    rw [← Nat.cast_add, he, ZMod.natCast_self]
  have hh (ε : Cube 1) : (m / 2) • step m ε = axis m (0 : Fin 1) := by
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    cases h : ε 0 <;> simp [step, axis, h, nsmul_eq_mul, ha]
  have hm0 := NeZero.pos m
  have ht (ε : Cube 1) : long q f ≤ (m : ℝ) ^ q * cost q f (step m ε) := by
    simp only [long, Fin.sum_univ_one]
    have h := path_cost hq f (step m ε) (m / 2) (by omega)
    rw [hh] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.div_le_self m 2)
        (by linarith)) (cost_nonneg _ _ _))
  rw [one_mul, short, mul_expect, ← Fintype.expect_const (ι := Cube 1) (long q f)]
  exact expect_le_expect fun ε _ => ht ε

end SharpMetricCotype
