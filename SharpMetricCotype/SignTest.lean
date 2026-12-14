module

public import SharpMetricCotype.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
/-! A finite product proof of the weighted test in (12).
Use the product in Cheng and Liu, Lemma 2.3 (arXiv:2612.09743),
with centred tests at different radii. -/
noncomputable section
namespace SharpMetricCotype.Lower
open Finset Enflo
open scoped BigOperators
variable {n : ℕ}

def factor (a : ℝ) (b : Bool) : ℂ := 1 + ((sign b * a : ℝ) : ℂ) * Complex.I

def test (a : Fin n → ℝ) (ε : Cube n) : ℝ :=
  (∏ i, factor (a i) (ε i)).im

theorem coefficient (a : Fin n → ℝ) (j : Fin n) :
    (𝔼 ε : Cube n, sign (ε j) * test a ε) = a j := by
  let f (i : Fin n) (b : Bool) := (if i = j then (sign b : ℂ) else 1) * factor (a i) b
  have h (i : Fin n) : ∑ b, f i b =
      (if i = j then (a j : ℂ) * Complex.I else 1) * 2 := by
    by_cases hi : i = j
    · subst i
      simp [f, factor, sign]
      ring
    simp [f, hi, factor, sign]
    ring
  have he := (Fintype.prod_sum (κ := fun _ : Fin n => Bool) f).symm
  simp only [h, f, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true,
    prod_const, card_univ, Fintype.card_fin] at he
  have him := congrArg Complex.im he
  simp [Complex.im_sum] at him
  rw [expect_eq_sum_div_card, div_eq_iff (by positivity)]
  rw [show ((2:ℂ)^n).re = (2:ℝ)^n by norm_cast] at him
  simpa [Cube, test, Fintype.card_fun] using him

theorem factor_bound {a t : ℝ} (ha : |a| ≤ t/2) (b : Bool) :
    ‖factor a b‖ ≤ Real.exp (t^2/4) := by
  have hh : a^2 ≤ t^2/4 := by nlinarith [sq_abs a, abs_nonneg a]
  have he : ‖factor a b‖ ^ 2 = 1 + a^2 := by
    cases b <;> simp [Complex.sq_norm, Complex.normSq_apply, factor, sign] <;> ring
  apply le_trans _ (Real.add_one_le_exp _)
  nlinarith [sq_nonneg (t^2/4), sq_nonneg t]

theorem factor_diff (a b : ℝ) (e : Bool) :
    ‖factor a e - factor b e‖ = |a-b| := by
  unfold factor
  rw [add_sub_add_left_eq_sub, ← sub_mul, ← Complex.ofReal_sub, ← mul_sub, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  cases e <;> simp [sign]

theorem product_bounds (s : Finset (Fin n)) (a b t : Fin n → ℝ)
    (ha : ∀ i, |a i| ≤ t i/2) (hb : ∀ i, |b i| ≤ t i/2) (ε : Cube n) :
    ‖∏ i ∈ s, factor (a i) (ε i)‖ ≤ Real.exp (∑ i ∈ s, t i ^ 2 / 4) ∧
    ‖(∏ i ∈ s, factor (a i) (ε i)) - ∏ i ∈ s, factor (b i) (ε i)‖ ≤
      Real.exp (∑ i ∈ s, t i ^ 2 / 4) * ∑ i ∈ s, |a i - b i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [prod_insert hi, sum_insert hi, Real.exp_add]
    constructor
    · rw [norm_mul]
      exact mul_le_mul (factor_bound (ha i) _) ih.1 (norm_nonneg _) (by positivity)
    let A := ∏ j ∈ s, factor (a j) (ε j)
    let B := ∏ j ∈ s, factor (b j) (ε j)
    let x := factor (a i) (ε i)
    let y := factor (b i) (ε i)
    have h : x*A - y*B = (x-y)*A + y*(A-B) := by ring
    rw [h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have hxy : ‖x-y‖ ≤ Real.exp (t i ^ 2/4) * |a i-b i| := by
      rw [show ‖x-y‖ = _ from factor_diff (a i) (b i) (ε i)]
      exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp_iff.mpr (by positivity))
    refine (add_le_add (mul_le_mul hxy ih.1 (norm_nonneg _) (by positivity))
      (mul_le_mul (factor_bound (hb i) (ε i)) ih.2 (norm_nonneg _) (by positivity))).trans ?_
    exact le_of_eq (by ring)

variable {S : Type*}

def TestAt (d : S → S → ℝ) (u : ℝ) (g : S → ℝ) : Prop :=
  (∀ x, |g x| ≤ 1/2) ∧ ∀ x y, |g x-g y| ≤ u * d x y

def combine (t : Fin n → ℝ) (g : Fin n → S → ℝ) (ε : Cube n) (x : S) :=
  test (fun i => t i * g i x) ε / Real.pi

theorem combine_test {d : S → S → ℝ} {u : ℝ} {t : Fin n → ℝ} {g : Fin n → S → ℝ}
    (ht : ∀ i, 0 ≤ t i) (hts : ∑ i, t i ^ 2 = 1)
    (hg : ∀ i, TestAt d (u*t i) (g i)) (ε : Cube n) :
    TestAt d u (combine t g ε) := by
  let a (x : S) (i : Fin n) := t i * g i x
  have ha (x : S) (i : Fin n) : |a x i| ≤ t i/2 := by
    unfold a
    rw [abs_mul, abs_of_nonneg (ht i), div_eq_mul_one_div (t i)]
    exact mul_le_mul_of_nonneg_left ((hg i).1 x) (ht i)
  have he : Real.exp (∑ i, t i ^ 2 / 4) ≤ Real.pi / 2 := by
    rw [← sum_div, hts]
    apply (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
    linarith [Real.pi_gt_three]
  constructor
  · intro x
    unfold combine test
    rw [abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos]
    exact (Complex.abs_im_le_norm _).trans
      ((product_bounds univ _ _ _ (ha x) (ha x) ε).1.trans (he.trans (by linarith)))
  intro x y
  have hd : (∑ i, |a x i - a y i|) ≤ u * d x y := by
    calc
      _ ≤ ∑ i, t i ^ 2 * (u * d x y) := by
        apply sum_le_sum
        intro i _
        unfold a
        rw [← mul_sub, abs_mul, abs_of_nonneg (ht i)]
        exact (mul_le_mul_of_nonneg_left ((hg i).2 x y) (ht i)).trans (le_of_eq (by ring))
      _ = _ := by rw [← sum_mul, hts, one_mul]
  unfold combine test
  rw [← sub_div, abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos,
    ← Complex.sub_im, mul_comm]
  exact (Complex.abs_im_le_norm _).trans
    ((product_bounds univ _ _ _ (ha x) (ha y) ε).2.trans
      (mul_le_mul (by linarith [Real.pi_pos]) hd (by positivity) Real.pi_pos.le))

end SharpMetricCotype.Lower
