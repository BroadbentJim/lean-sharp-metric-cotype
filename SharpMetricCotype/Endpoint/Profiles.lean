import SharpMetricCotype.Endpoint.Combine

/-! Continuous inverse scales. Test families are zero below inverse radius one.
This eliminates any selection in the scale variable. -/
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

open Lower MeasureTheory
variable {S : Type} [Fintype S] {α t D : ℝ}

def tail (D : ℝ) (u : ℝ) := if D ≤ u then (1:ℝ) else 0

theorem tail_int (ha : 0 < α) (hD : 0 < D) :
    IntegrableOn (fun u => density α u * tail D u) (Set.Ioi 0) := by
  have h : IntegrableOn (density α) (Set.Ici D) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_rpow_of_lt (show -α-1 < -1 by linarith) hD
  refine (h.integrable_indicator measurableSet_Ici).integrableOn.congr_fun ?_ measurableSet_Ioi
  intro u _
  simp [tail,Set.indicator,mul_ite]

lemma tail_mass (ha : 0 < α) (hD : 0 < D) :
    mass α (tail D) = D^(-α)/α := by
  have hh : (fun u => density α u * tail D u) = (Set.Ici D).indicator (density α) := by
    ext u; simp [tail,Set.indicator,mul_ite]
  rw [mass,hh,setIntegral_indicator measurableSet_Ici,
    Set.inter_eq_self_of_subset_right (Set.Ici_subset_Ioi.mpr hD),integral_Ici_eq_integral_Ioi]
  unfold density
  rw [integral_Ioi_rpow_of_lt (show -α-1 < -1 by linarith) hD,sub_add_cancel,neg_div_neg_eq]

structure Profile (S : Type) where
  test : ℝ → Tests S
  off : ∀ {u f}, u < 1 → (test u).ok f → f = 0
  mono : ∀ {u v f}, u ≤ v → (test u).ok f → (test v).ok f

namespace Profile
variable (P : Profile S)

def value (μ : S → ℝ) (u : ℝ) := (P.test u).gauge μ
def level (α : ℝ) (μ : S → ℝ) := mass α (P.value μ)

lemma off_value (μ : S → ℝ) {u : ℝ} (hu : u < 1) : P.value μ u = 0 := by
  apply le_antisymm _ ((P.test u).nonneg μ)
  apply (P.test u).least
  intro g hg
  simp [P.off hu hg,pair]

lemma increasing (μ : S → ℝ) : Monotone (P.value μ) := by
  intro u v h
  exact (P.test u).least fun _ hf => (P.test v).le (P.mono h hf)

lemma int (ha : 0 < α) (ht : 0 ≤ t) (μ : S → ℝ) :
    IntegrableOn (fun u => density α u * P.value μ (u*t)) (Set.Ioi 0) := by
  have hd : 0 < 1/(1+t) := by positivity
  refine ((tail_int ha hd).mul_const (tv μ)).mono' ?_ ?_
  · have hm : Monotone (fun u => P.value μ (u*t)) :=
      fun _ _ h => P.increasing μ (mul_le_mul_of_nonneg_right h ht)
    have hdens : Measurable (density α) := by unfold density; fun_prop
    exact (hdens.mul hm.measurable).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with u hu
  change 0 < u at hu
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (density_nn _ hu)
    (show 0 ≤ P.value μ (u*t) from (P.test _).nonneg μ)),tail]
  split
  · rw [mul_one]
    exact mul_le_mul_of_nonneg_left ((P.test _).upper _) (density_nn _ hu)
  · rename_i h
    have h' := (lt_div_iff₀ (by positivity : 0 < 1+t)).mp (lt_of_not_ge h)
    rw [P.off_value _ (by nlinarith : u*t < 1)]
    simp

lemma integrable (ha : 0 < α) (μ : S → ℝ) :
    IntegrableOn (fun u => density α u * P.value μ u) (Set.Ioi 0) := by
  simpa using P.int ha zero_le_one μ

lemma nn (α : ℝ) (μ : S → ℝ) : 0 ≤ P.level α μ := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with u hu
  exact mul_nonneg (density_nn _ hu) ((P.test u).nonneg μ)

lemma upper (ha : 0 < α) (μ : S → ℝ) : P.level α μ ≤ (1/α) * tv μ := by
  have h := integral_mono_ae (P.integrable ha μ) ((tail_int ha zero_lt_one).mul_const (tv μ))
  rw [integral_mul_const] at h
  have he : mass α (tail 1) = 1/α := by rw [tail_mass ha zero_lt_one,Real.one_rpow]
  rw [← he]
  apply h
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with u hu
  rw [tail]
  split
  · rw [mul_one]
    exact mul_le_mul_of_nonneg_left ((P.test u).upper μ) (density_nn _ hu)
  · rename_i h
    rw [P.off_value μ (lt_of_not_ge h)]; simp

lemma seminorms (Q : ℕ → Profile S) (ha : 0 < α) :
    Seminorms (fun j => (Q j).level α) := by
  refine ⟨fun j => (Q j).nn α,?_,?_⟩
  · intro j μ ν
    have h := integral_mono_ae ((Q j).integrable ha (μ+ν))
      (((Q j).integrable ha μ).add ((Q j).integrable ha ν))
    simp only [Pi.add_apply] at h
    rw [integral_add ((Q j).integrable ha μ) ((Q j).integrable ha ν)] at h
    apply h
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with u hu
    simp only [Pi.add_apply,← mul_add]
    exact mul_le_mul_of_nonneg_left (((Q j).test u).add _ _) (density_nn _ hu)
  intro j c μ
  simp only [level,mass,value,Tests.smul,mul_left_comm _ |c|,integral_const_mul]

end Profile

end SharpMetricCotype.Endpoint
