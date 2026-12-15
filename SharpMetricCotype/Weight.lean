module

public import SharpMetricCotype.Radii

@[expose] public section
/-! Recover the cotype norm from nonnegative Euclidean weights. -/
noncomputable section
namespace SharpMetricCotype.Lower
open Finset Enflo
open scoped BigOperators
variable {q : ℝ} {n : ℕ}

theorem weighted_dual_ge_two (hq : 2 ≤ q) (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) →
      ∑ i, t i ^ 2 = 1 → ∑ i, t i ^ (1+(1-2/q)) * a i ≤ B) :
    (∑ i, a i ^ q) ^ (1/q) ≤ B := by
  have hq' : 0 < q := by linarith
  let L := (∑ i, a i ^ q) ^ (1/q)
  change L ≤ B
  by_cases hL : L ≤ 0
  · exact hL.trans hB
  have hp := lt_of_not_ge hL
  let b (i : Fin n) := a i / L
  have hb (i) : 0 ≤ b i := div_nonneg (ha i) hp.le
  let t (i : Fin n) := b i ^ (q/2)
  have ht (i) : 0 ≤ t i := Real.rpow_nonneg (hb i) _
  have hs : ∑ i, b i ^ q = 1 := by
    have he : L ^ q = ∑ i, a i ^ q := by
      unfold L
      rw [← Real.rpow_mul (sum_nonneg fun i _ => Real.rpow_nonneg (ha i) _),
        one_div_mul_cancel hq'.ne', Real.rpow_one]
    simp_rw [b, fun i => Real.div_rpow (ha i) hp.le q, ← sum_div]
    rw [← he, div_self (by positivity)]
  have he (i) : t i ^ 2 = b i ^ q := by
    unfold t
    rw [← Real.rpow_mul_natCast (hb i)]
    norm_num
  have hw (i) : t i ^ (1+(1-2/q)) * a i = b i ^ q * L := by
    have hw' : b i * L = a i := div_mul_cancel₀ _ hp.ne'
    unfold t
    rw [← Real.rpow_mul (hb i), show q/2 * (1+(1-2/q)) = q-1 by field_simp; ring,
      ← hw', ← mul_assoc]
    have he' := Real.rpow_add_of_nonneg (hb i) (by linarith : 0 ≤ q-1) (by norm_num : (0:ℝ) ≤ 1)
    rw [sub_add_cancel, Real.rpow_one] at he'
    rw [he']
  have hv := h t ht (by simp_rw [he]; exact hs)
  simpa only [hw, ← sum_mul, hs, one_mul] using hv

theorem weighted_dual (hq : 2 < q) (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) →
      ∑ i, t i ^ 2 = 1 → ∑ i, t i ^ (1+(1-2/q)) * a i ≤ B) :
    (∑ i, a i ^ q) ^ (1/q) ≤ B :=
  weighted_dual_ge_two hq.le a ha hB h

theorem jensen_ge_two {ι : Type*} [Fintype ι] [Nonempty ι] (hq : 2 ≤ q)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (𝔼 i, a i) ≤ (𝔼 i, a i ^ q) ^ (1/q) := by
  have hq' : 0 < q := by linarith
  have hh : 0 < (Fintype.card ι : ℝ) := by positivity
  have hw := Real.rpow_sum_le_const_mul_sum_rpow univ a (show 1 ≤ q by linarith)
  simp only [fun i => abs_of_nonneg (ha i),card_univ] at hw
  have he : 0 ≤ 𝔼 i, a i ^ q := expect_nonneg fun i _ => Real.rpow_nonneg (ha i) _
  apply (Real.rpow_le_rpow_iff (expect_nonneg fun i _ => ha i) (by positivity) hq').mp
  rw [← Real.rpow_mul he, one_div_mul_cancel hq'.ne', Real.rpow_one,
    expect_eq_sum_div_card, expect_eq_sum_div_card, card_univ,
    Real.div_rpow (sum_nonneg fun i _ => ha i) hh.le]
  rw [Real.rpow_sub_one hh.ne'] at hw
  exact (div_le_iff₀ (by positivity)).mpr (hw.trans_eq (by ring))

theorem jensen {ι : Type*} [Fintype ι] [Nonempty ι] (hq : 2 < q)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (𝔼 i, a i) ≤ (𝔼 i, a i ^ q) ^ (1/q) :=
  jensen_ge_two hq.le a ha

variable {S : Type*} [Fintype S] {d : S → S → ℝ}

theorem W_cotype (hd : ∀ x y, 0 ≤ d x y) (hq : 2 < q) (z : S)
    (μ : Fin n → S → ℝ) (hμ : ∀ j, ∑ x, μ j x = 0) :
    (∑ i, W d (1-2/q) (μ i) ^ q) ^ (1/q) ≤ Real.pi *
      (𝔼 ε, W d (1-2/q) (rademacherSum μ ε) ^ q) ^ (1/q) := by
  have hq' : 0 < q := by linarith
  have ha : 0 < 1-2/q := sub_pos.mpr ((div_lt_one hq').mpr hq)
  have hb : 1-2/q < 1 := sub_lt_self _ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (jensen hq (fun ε => W d (1-2/q) (rademacherSum μ ε)) (fun _ => W_nn hd _ _)) Real.pi_pos.le)
  exact weighted_dual hq _ (fun _ => W_nn hd _ _)
    (mul_nonneg Real.pi_pos.le (expect_nonneg fun _ _ => W_nn hd _ _))
    (fun _ ht hts => integrated hd ha hb z ht hts μ hμ)

end SharpMetricCotype.Lower
