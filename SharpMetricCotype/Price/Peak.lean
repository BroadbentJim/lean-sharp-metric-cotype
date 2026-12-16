import SharpMetricCotype.Price.Centre
import SharpMetricCotype.Price.Selection

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Endpoint
namespace Bits

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] {r : ℝ}
    {k s t : ℕ}

lemma best (x : S → I → UnitBit) (μ : S → ℝ) (s : ℕ) :
    ∃ T : Finset I, T.card ≤ s ∧
    ∀ U : Finset I, U.card ≤ s → tv (mix x μ U) ≤ tv (mix x μ T) := by
  let F := univ.filter fun T : Finset I => T.card ≤ s
  obtain ⟨T,hT,h⟩ := exists_max_image F (fun U => tv (mix x μ U))
    (show F.Nonempty from ⟨∅,by simp [F]⟩)
  exact ⟨T,(mem_filter.mp hT).2,fun U hU => h U (mem_filter.mpr ⟨mem_univ _,hU⟩)⟩

def peak (x : S → I → UnitBit) (μ : S → ℝ) (s : ℕ) :=
  tv (mix x μ (best x μ s).choose)

lemma peak_nn (x : S → I → UnitBit) (μ : S → ℝ) (s : ℕ) : 0 ≤ peak x μ s := tv_nn _

lemma peak_le {x : S → I → UnitBit} {μ : S → ℝ} {B : ℝ}
    (h : ∀ T : Finset I, T.card ≤ s → tv (mix x μ T) ≤ B) :
    peak x μ s ≤ B := h _ (best x μ s).choose_spec.1

lemma le_peak (x : S → I → UnitBit) (μ : S → ℝ) {T : Finset I} (h : T.card ≤ s) :
    tv (mix x μ T) ≤ peak x μ s := (best x μ s).choose_spec.2 T h

lemma peak_add (x : S → I → UnitBit) (μ ν : S → ℝ) (s : ℕ) :
    peak x (μ+ν) s ≤ peak x μ s + peak x ν s := by
  apply peak_le
  intro T hT
  have h : mix x (μ+ν) T = mix x μ T + mix x ν T := by
    ext z; simp [mix,add_mul,sum_add_distrib]
  rw [h]
  exact (tv_add _ _).trans (add_le_add (le_peak x μ hT) (le_peak x ν hT))

lemma peak_smul (x : S → I → UnitBit) (a : ℝ) (μ : S → ℝ) (s : ℕ) :
    peak x (a • μ) s = |a| * peak x μ s := by
  have h (T : Finset I) : tv (mix x (a • μ) T) = |a| * tv (mix x μ T) := by
    rw [← tv_smul]
    congr 1; ext z; simp [mix,mul_assoc,mul_sum]
  apply le_antisymm
  · apply peak_le
    intro T ht
    rw [h]
    exact mul_le_mul_of_nonneg_left (le_peak x μ ht) (abs_nonneg _)
  · unfold peak
    rw [← h]
    exact le_peak _ _ (best x μ s).choose_spec.1

lemma peak_full (x : S → I → UnitBit) (μ : S → ℝ) :
    peak x μ (Fintype.card I) = tv (mix x μ univ) := by
  refine le_antisymm (peak_le fun T _ => ?_) (le_peak _ _ (by simp))
  have h := contract x μ univ T (fun _ => origin)
  have he : (fun a => mask univ (x a) (fun _ => origin)) = x := by ext a i; simp [mask]
  rw [he] at h
  exact h

lemma mix_sum (x : S → I → UnitBit) (μ : Fin k → S → ℝ) (T : Finset I) (σ : Cube k) :
    mix x (rademacherSum μ σ) T = rademacherSum (fun i => mix x (μ i) T) σ := by
  ext z
  simp only [mix,rademacherSum,Finset.sum_apply,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by cases σ i <;> simp [mix]

lemma common_bound (x : S → I → UnitBit) (μ : Fin k → S → ℝ)
    {T : Finset I} (ht : T.card ≤ t) :
    size (fun i => tv (mix x (μ i) T)) ≤ Real.sqrt 2 * 𝔼 σ, peak x (rademacherSum μ σ) t := by
  refine (tv_two (fun i => mix x (μ i) T)).trans
    (mul_le_mul_of_nonneg_left (expect_le_expect fun σ _ => ?_) (by positivity))
  rw [← mix_sum]
  exact le_peak _ _ ht

end Bits

end SharpMetricCotype.Price
