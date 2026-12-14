module

public import SharpMetricCotype.Radius
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section
/-! Integration in inverse radius. The substitution u = 1/R
turns the density into u^(-α-1). -/
noncomputable section
namespace SharpMetricCotype.Lower
open MeasureTheory Finset Enflo
open scoped BigOperators
variable {S : Type*} [Fintype S] {d : S → S → ℝ} {α u : ℝ}

def density (α : ℝ) (u : ℝ) := u ^ (-α-1)

def mass (α : ℝ) (f : ℝ → ℝ) :=
  ∫ u in Set.Ioi (0:ℝ), density α u * f u

theorem density_nn (α : ℝ) (hu : 0 < u) : 0 ≤ density α u :=
  Real.rpow_nonneg hu.le _

theorem mass_scale (α : ℝ) {t : ℝ} (ht : 0 < t) (f : ℝ → ℝ) :
    mass α (fun u => f (u*t)) = t^α * mass α f := by
  have h := integral_comp_mul_left_Ioi' (fun u => density α u * f u) 0 ht
  rw [mul_zero, smul_eq_mul] at h
  unfold mass
  rw [← h, ← mul_assoc, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  change 0 < u at hu
  dsimp only [density]
  rw [Real.mul_rpow ht.le hu.le, Real.rpow_sub_one ht.ne', Real.rpow_neg ht.le, mul_comm u t]
  field_simp

theorem P_nonneg (hd : ∀ x y, 0 ≤ d x y) (hu : 0 ≤ u) (μ : S → ℝ) :
    0 ≤ P d u μ := by
  have hg : TestAt d u (fun _ => 0) :=
    ⟨fun _ => by norm_num, fun x y => by simpa using mul_nonneg hu (hd x y)⟩
  simpa [pair] using pair_le hd hu μ hg

theorem P_mono (hd : ∀ x y, 0 ≤ d x y) {v : ℝ} (hu : 0 ≤ u)
    (hv : u ≤ v) (μ : S → ℝ) : P d u μ ≤ P d v μ := by
  obtain ⟨g,hg,he,_⟩ := maximiser hd hu μ
  rw [← he]
  exact pair_le hd (hu.trans hv) μ ⟨hg.1,fun x y =>
    ((hg.2 x y).trans (mul_le_mul_of_nonneg_right hv (hd x y)))⟩

theorem P_bounds (hd : ∀ x y, 0 ≤ d x y) (hu : 0 ≤ u)
    {μ : S → ℝ} (hμ : ∑ x, μ x = 0) (z : S) :
    P d u μ ≤ u * ∑ x, |μ x| * d x z ∧ P d u μ ≤ ∑ x, |μ x| := by
  obtain ⟨g,hg,he,_⟩ := maximiser hd hu μ
  rw [← he]
  constructor
  · have h : pair μ g = ∑ x, μ x * (g x - g z) := by
      simp [pair, mul_sub, sum_sub_distrib, ← sum_mul, hμ]
    rw [h, mul_sum]
    apply sum_le_sum
    intro i _
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_left_comm u]
    exact mul_le_mul_of_nonneg_left (hg.2 i z) (abs_nonneg _)
  apply sum_le_sum
  intro i _
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [(hg.1 i)])

theorem P_integrable (hd : ∀ x y, 0 ≤ d x y) (ha : 0 < α) (hb : α < 1)
    (z : S) {μ : S → ℝ} (hμ : ∑ x, μ x = 0) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun u => density α u * P d (u*t) μ) (Set.Ioi 0) := by
  have hm : Monotone (fun u : ℝ => P d (max u 0 * t) μ) := by
    intro u v huv
    exact P_mono hd (mul_nonneg (le_max_right _ _) ht)
      (mul_le_mul_of_nonneg_right (max_le_max_right 0 huv) ht) μ
  have hf : ∀ A : Set ℝ, MeasurableSet A → A ⊆ Set.Ioi 0 →
      AEStronglyMeasurable (fun u => density α u * P d (u*t) μ) (volume.restrict A) := by
    intro A hA hs
    have hh : Measurable (density α) := by unfold density; fun_prop
    apply (hh.mul hm.measurable).aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem hA] with x hx
    change density α x * P d (max x 0 * t) μ = density α x * P d (x*t) μ
    rw [max_eq_left (le_of_lt (show 0 < x from hs hx))]
  have he : Set.Ioc (0:ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := by
    rw [Set.Ioc_union_Ioi (le_max_right _ _), min_eq_left (by norm_num)]
  rw [← he, integrableOn_union]
  constructor
  · have hi : IntegrableOn (fun x : ℝ => x ^ (-α)) (Set.Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num)).mpr (by linarith)
    apply (hi.mul_const (t * ∑ x, |μ x| * d x z)).mono'
      (hf _ measurableSet_Ioc Set.Ioc_subset_Ioi_self)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx' : 0 < x := hx.1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (density_nn α hx')
      (P_nonneg hd (mul_nonneg hx'.le ht) μ))]
    refine (mul_le_mul_of_nonneg_left (P_bounds hd (mul_nonneg hx'.le ht) hμ z).1
      (density_nn α hx')).trans_eq ?_
    unfold density
    rw [Real.rpow_sub_one hx'.ne']
    field_simp
  · have hi := integrableOn_Ioi_rpow_of_lt (show -α-1 < -1 by linarith) (by norm_num : (0:ℝ) < 1)
    apply (hi.mul_const (∑ x, |μ x|)).mono' (hf _ measurableSet_Ioi (Set.Ioi_subset_Ioi (by norm_num)))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := lt_trans zero_lt_one hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (density_nn α hx')
      (P_nonneg hd (mul_nonneg hx'.le ht) μ))]
    exact mul_le_mul_of_nonneg_left (P_bounds hd (mul_nonneg hx'.le ht) hμ z).2 (density_nn α hx')

def W (d : S → S → ℝ) (α : ℝ) (μ : S → ℝ) := mass α (fun u => P d u μ)

theorem P_int (hd : ∀ x y, 0 ≤ d x y) (ha : 0 < α) (hb : α < 1)
    (z : S) {μ : S → ℝ} (hμ : ∑ x, μ x = 0) :
    IntegrableOn (fun u => density α u * P d u μ) (Set.Ioi 0) := by
  simpa using P_integrable hd ha hb z hμ zero_le_one

theorem W_nn (hd : ∀ x y, 0 ≤ d x y) (α : ℝ) (μ : S → ℝ) : 0 ≤ W d α μ := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact mul_nonneg (density_nn α hu) (P_nonneg hd (le_of_lt hu) _)

variable {n : ℕ}

theorem signed_zero (μ : Fin n → S → ℝ) (hμ : ∀ j, ∑ x, μ j x = 0) (ε : Cube n) :
    ∑ x, rademacherSum μ ε x = 0 := by
  have h (x : S) : rademacherSum μ ε x = ∑ i, (if ε i then μ i else -μ i) x := by
    rw [rademacherSum, Finset.sum_apply]
  simp_rw [h]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  split <;> simp [hμ]

theorem integrated (hd : ∀ x y, 0 ≤ d x y) (ha : 0 < α) (hb : α < 1) (z : S)
    {t : Fin n → ℝ} (ht : ∀ i, 0 ≤ t i) (hts : ∑ i, t i ^ 2 = 1)
    (μ : Fin n → S → ℝ) (hμ : ∀ j, ∑ x, μ j x = 0) :
    ∑ i, t i ^ (1+α) * W d α (μ i) ≤
      Real.pi * 𝔼 ε, W d α (rademacherSum μ ε) := by
  let L (i : Fin n) (u : ℝ) := t i * (density α u * P d (u*t i) (μ i))
  let R (ε : Cube n) (u : ℝ) := density α u * P d u (rademacherSum μ ε)
  let ν := volume.restrict (Set.Ioi (0:ℝ))
  have hi (i : Fin n) (_ : i ∈ univ) : Integrable (L i) ν :=
    (P_integrable hd ha hb z (hμ i) (ht i)).const_mul _
  have hj (ε : Cube n) (_ : ε ∈ univ) : Integrable (R ε) ν :=
    P_int hd ha hb z (signed_zero μ hμ ε)
  have he (i : Fin n) : (∫ u, L i u ∂ν) = t i ^ (1+α) * W d α (μ i) := by
    unfold L ν
    rw [integral_const_mul]
    rcases (ht i).eq_or_lt with h|h
    · rw [← h, Real.zero_rpow (by positivity : (1:ℝ)+α ≠ 0), zero_mul, zero_mul]
    have hh := mass_scale α h (fun u => P d u (μ i))
    unfold W mass at *
    rw [hh, Real.rpow_add h, Real.rpow_one, mul_assoc]
  have h := integral_mono_ae (integrable_finsetSum univ hi)
    (((integrable_finsetSum univ hj).div_const (Fintype.card (Cube n) : ℝ)).const_mul Real.pi)
  rw [integral_finsetSum _ hi, integral_const_mul, integral_div, integral_finsetSum _ hj] at h
  simp_rw [he] at h
  rw [expect_eq_sum_div_card, card_univ]
  apply h
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with u hu
  have hh := mul_le_mul_of_nonneg_left (one_radius hd (le_of_lt hu) ht hts μ) (density_nn α hu)
  rw [expect_eq_sum_div_card, card_univ, mul_sum, mul_left_comm _ Real.pi, ← mul_div_assoc,
    mul_sum] at hh
  simpa only [L, R, mul_left_comm (density α u)] using hh

end SharpMetricCotype.Lower
