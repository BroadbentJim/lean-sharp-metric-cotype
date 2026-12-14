module

public import SharpMetricCotype.Grid

@[expose] public section

/-! The finite block step. The hypotheses on the smoothed maps control only their
approximation errors and short increments in their own blocks. -/
noncomputable section
namespace SharpMetricCotype
open Finset Enflo
open scoped BigOperators
variable {X : Type*} [NormedAddCommGroup X] {n m d k s : ℕ} {q K B : ℝ}

/-- The unrooted approximation cost. -/
def err [NeZero m] (q : ℝ) (f g : Torus n m → X) :=
  𝔼 x, ‖f x - g x‖ ^ q

theorem three_terms (hq : 0 ≤ q) (a b c : X) :
    ‖a + b + c‖ ^ q ≤ (3 : ℝ) ^ q * (‖a‖ ^ q + ‖b‖ ^ q + ‖c‖ ^ q) := by
  let u := max (max ‖a‖ ‖b‖) ‖c‖
  have ha : ‖a‖ ≤ u := (le_max_left _ _).trans (le_max_left _ _)
  have hb : ‖b‖ ≤ u := (le_max_right _ _).trans (le_max_left _ _)
  have hc : ‖c‖ ≤ u := le_max_right _ _
  have hu : 0 ≤ u := (norm_nonneg _).trans ha
  have ht : ‖a + b + c‖ ≤ 3 * u := by linarith [norm_add_le (a+b) c, norm_add_le a b]
  apply (Real.rpow_le_rpow (norm_nonneg _) ht hq).trans
  rw [Real.mul_rpow (by norm_num) hu]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ha' : 0 ≤ ‖a‖ ^ q := by positivity
  have hb' : 0 ≤ ‖b‖ ^ q := by positivity
  have hc' : 0 ≤ ‖c‖ ^ q := by positivity
  unfold u
  simp only [max_def]
  split_ifs <;> linarith

theorem cost_approx [NeZero m] (hq : 0 ≤ q) (f g : Torus n m → X) (v : Torus n m) :
    cost q f v ≤ (3 : ℝ) ^ q * (cost q g v + 2 * err q f g) := by
  have ht (x : Torus n m) :
      ‖f (x+v) - f x‖ ^ q ≤ (3 : ℝ) ^ q *
        (‖f (x+v) - g (x+v)‖ ^ q + ‖g (x+v) - g x‖ ^ q + ‖f x - g x‖ ^ q) := by
    have h := three_terms hq (f (x+v) - g (x+v)) (g (x+v) - g x) (g x - f x)
    rw [sub_add_sub_cancel, sub_add_sub_cancel, norm_sub_rev (g x) (f x)] at h
    exact h
  have h := expect_le_expect (s := univ) (fun x _ => ht x)
  have he := mean_shift v (fun x => ‖f x - g x‖ ^ q)
  rw [← mul_expect, expect_add_distrib, expect_add_distrib, he] at h
  unfold cost err
  convert h using 1
  ring

/-- The two analytic estimates needed from block smoothing at stride s.
Both sides use q-th moments. The sums over blocks use counting measure. -/
structure BlockBounds (q B : ℝ) (k d m s : ℕ) [NeZero m] [NeZero s]
    (f : Torus (k*d) (m*s) → X) (g : Fin k → Torus (k*d) (m*s) → X) : Prop where
  approx : (d : ℝ) * ∑ i, err q f (g i) ≤ B * (↑(m*s) : ℝ) ^ q * short q f
  steps : (∑ i, 𝔼 ε : Cube d, cost q (g i) (block m s i d (step m ε))) ≤
    B * (s : ℝ) ^ q * short q f

theorem approx_sum [NeZero m] [NeZero s] (hq : 2 ≤ q) (hB : 0 ≤ B)
    (hd : k*d ≤ m^2) (f : Torus (k*d) (m*s) → X)
    (g : Fin k → Torus (k*d) (m*s) → X)
    (he : ∀ i, err q f (g i) ≤ B * (s:ℝ)^q * short q f) :
    (d:ℝ) * (∑ i, err q f (g i)) ≤ B * (↑(m*s):ℝ)^q * short q f := by
  have hm : (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have hdim : (k:ℝ)*d ≤ (m:ℝ)^q := by
    have h : (k:ℝ)*d ≤ (m:ℝ)^2 := by exact_mod_cast hd
    rw [← Real.rpow_two] at h
    exact h.trans (Real.rpow_le_rpow_of_exponent_le hm hq)
  have h0 := short_nonneg q f
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun i _ => he i))
    (Nat.cast_nonneg d)).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
    Real.mul_rpow (by positivity) (by positivity)]
  have h := mul_le_mul_of_nonneg_right hdim
    (show 0 ≤ B * (s:ℝ)^q * short q f by positivity)
  linarith only [h]

theorem Admissible.block_step [NeZero m] [NeZero s] (hq : 0 ≤ q) (hm : 2 ∣ m)
    (hK : 1 ≤ K) (hB : 0 ≤ B) (a : Admissible X q d m K)
    (smooth : ∀ f : Torus (k*d) (m*s) → X, ∃ g, BlockBounds q B k d m s f g) :
    Admissible X q (k*d) (m*s) ((3 : ℝ) ^ q * (3 * B) * K) := by
  intro f
  obtain ⟨g,hg⟩ := smooth f
  have hK0 : 0 ≤ K := by linarith
  let e : Fin k × Fin d ≃ Fin (k*d) := finProdFinEquiv
  let U (i : Fin k) := 𝔼 ε : Cube d, cost q (g i) (block m s i d (step m ε))
  have hi (i : Fin k) :
      (∑ j : Fin d, cost q f (axis (m*s) (e (i,j)))) ≤
        (3 : ℝ)^q * (K * (m:ℝ)^q * U i + 2 * (d:ℝ) * err q f (g i)) := by
    have hp := a.pull (g i) (block m s i d)
    simp_rw [block_axis hm] at hp
    apply (sum_le_sum (s := univ) (fun j _ => cost_approx hq f (g i)
      (axis (m*s) (e (i,j))))).trans
    rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc (d:ℝ), mul_comm (d:ℝ) 2]
    exact mul_le_mul_of_nonneg_left (add_le_add_left hp _) (by positivity)
  unfold long
  rw [← e.sum_comp (fun j => cost q f (axis (m*s) j)), Fintype.sum_prod_type]
  refine (sum_le_sum (fun i _ => hi i)).trans ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, mul_assoc 2]
  have hu : (∑ i, U i) ≤ B * (s:ℝ)^q * short q f := hg.steps
  have h0 := add_le_add (mul_le_mul_of_nonneg_left hu
    (show 0 ≤ K * (m:ℝ)^q by positivity))
    (mul_le_mul_of_nonneg_left hg.approx (by norm_num : (0:ℝ) ≤ 2))
  apply (mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ (3:ℝ)^q)).trans
  rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
  have he := short_nonneg q f
  have hp := mul_nonneg (sub_nonneg.mpr hK)
    (show 0 ≤ (3:ℝ)^q * B * (m:ℝ)^q * (s:ℝ)^q * short q f by positivity)
  linarith only [hp]

end SharpMetricCotype
