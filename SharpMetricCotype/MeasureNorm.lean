module

public import SharpMetricCotype.Weight
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
/-! Norm properties of the integrated support function. -/
noncomputable section
namespace SharpMetricCotype.Lower
open MeasureTheory Finset Enflo
open scoped BigOperators
variable {S : Type*} [Fintype S] {d : S → S → ℝ} {α u : ℝ}

theorem P_smul (hd : ∀ x y, 0 ≤ d x y) (hu : 0 ≤ u) (c : ℝ) (μ : S → ℝ) :
    P d u (c • μ) = |c| * P d u μ := by
  have hn {g : S → ℝ} (hg : TestAt d u g) : TestAt d u (-g) := by
    constructor
    · simpa using hg.1
    intro x y
    rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]
    exact hg.2 x y
  have he (g : S → ℝ) : pair (c • μ) g = c * pair μ g := by
    simp [pair, mul_sum, mul_assoc]
  have hm (g : S → ℝ) : pair μ (-g) = -pair μ g := by simp [pair]
  obtain ⟨g,hg,eg,_⟩ := maximiser hd hu μ
  obtain ⟨f,hf,ef,_⟩ := maximiser hd hu (c • μ)
  rcases le_total 0 c with h|h
  · rw [abs_of_nonneg h]
    apply le_antisymm
    · rw [← ef, he]
      exact mul_le_mul_of_nonneg_left (pair_le hd hu μ hf) h
    rw [← eg, ← he]
    exact pair_le hd hu _ hg
  rw [abs_of_nonpos h]
  apply le_antisymm
  · rw [← ef, he]
    have ht := mul_le_mul_of_nonneg_left (pair_le hd hu μ (hn hf)) (neg_nonneg.mpr h)
    rwa [hm, neg_mul_neg] at ht
  have ht := pair_le hd hu (c • μ) (hn hg)
  rwa [he, hm, eg, mul_neg, ← neg_mul] at ht

theorem W_smul (hd : ∀ x y, 0 ≤ d x y) (α c : ℝ) (μ : S → ℝ) :
    W d α (c • μ) = ‖c‖ * W d α μ := by
  unfold W mass
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp
  rw [P_smul hd (le_of_lt hu), mul_left_comm]

theorem W_add (hd : ∀ x y, 0 ≤ d x y) (ha : 0 < α) (hb : α < 1) (z : S)
    {μ ν : S → ℝ} (hμ : ∑ x, μ x = 0) (hν : ∑ x, ν x = 0) :
    W d α (μ+ν) ≤ W d α μ + W d α ν := by
  have hs : ∑ x, (μ+ν) x = 0 := by simp [sum_add_distrib, hμ, hν]
  unfold W mass
  have hi := P_int hd ha hb z hμ
  have hj := P_int hd ha hb z hν
  rw [← integral_add hi hj]
  apply setIntegral_mono_on (P_int hd ha hb z hs) (hi.add hj) measurableSet_Ioi
  intro u hu
  simp only [Pi.add_apply, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (density_nn α hu)
  obtain ⟨g,hg,eg,_⟩ := maximiser hd (le_of_lt hu) (μ+ν)
  rw [← eg, show pair (μ+ν) g = pair μ g + pair ν g by simp [pair, add_mul, sum_add_distrib]]
  exact add_le_add (pair_le hd (le_of_lt hu) μ hg) (pair_le hd (le_of_lt hu) ν hg)

theorem pos_mass {f : ℝ → ℝ} (hi : IntegrableOn (fun u => density α u * f u) (Set.Ioi 0))
    (hn : ∀ u, 0 < u → 0 ≤ f u) (hp : ∀ u, 1 < u → 0 < f u) :
    0 < mass α f := by
  have h : 0 ≤ᵐ[volume.restrict (Set.Ioi (0:ℝ))] fun u => density α u * f u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_nonneg (density_nn α hu) (hn u hu)
  apply (integral_pos_iff_support_of_nonneg_ae h hi).mpr
  refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Ioi (1:ℝ)) ?_)
  · rw [Measure.restrict_apply measurableSet_Ioi, Set.inter_eq_left.mpr
      (Set.Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1))]
    exact isOpen_Ioi.measure_pos volume Set.nonempty_Ioi
  intro u hu
  exact (mul_pos (Real.rpow_pos_of_pos (lt_trans zero_lt_one hu) _) (hp u hu)).ne'

theorem W_definite (hd : ∀ x y, 0 ≤ d x y) (hd' : ∀ x y, x ≠ y → 1 ≤ d x y)
    (ha : 0 < α) (hb : α < 1) {μ : S → ℝ} (hμ : ∑ x, μ x = 0) :
    W d α μ = 0 ↔ μ = 0 := by
  classical
  constructor
  · intro h
    funext i
    change μ i = 0
    by_contra hi
    apply (ne_of_gt (pos_mass (P_int hd ha hb i hμ) (fun u hu => P_nonneg hd hu.le μ) _)) h
    intro u hu
    let g : S → ℝ := fun j => if j = i then (if 0 < μ i then 1/2 else -1/2) else 0
    have hg : TestAt d u g := by
      have hh (j) : |g j| ≤ 1/2 := by unfold g; split_ifs <;> norm_num
      refine ⟨hh, fun x y => ?_⟩
      by_cases he : x = y
      · rw [he, sub_self, abs_zero]
        exact mul_nonneg (by linarith) (hd y y)
      exact (abs_sub _ _).trans ((show |g x| + |g y| ≤ 1 by linarith [hh x, hh y]).trans
        (one_le_mul_of_one_le_of_one_le hu.le (hd' x y he)))
    apply lt_of_lt_of_le _ (pair_le hd (zero_le_one.trans hu.le) μ hg)
    simp [pair, g, mul_ite]
    split <;> grind
  intro h
  subst μ
  simpa using W_smul hd α 0 (0 : S → ℝ)

end SharpMetricCotype.Lower
