import SharpMetricCotype.Price.Peak

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Endpoint
namespace Bits
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] {k s t : ℕ}

lemma switch_mix (x y : S → I → UnitBit) (μ : S → ℝ) (T : Finset I) :
    tv (mix x μ T) ≤ tv (mix y μ T) + ∑ u, |μ u| * tv (read T (x u) - read T (y u)) := by
  have h := tv_add (mix y μ T) (mix x μ T - mix y μ T)
  rw [add_sub_cancel] at h
  refine h.trans (add_le_add_right ?_ _)
  simp only [tv,Pi.sub_apply,mix,← sum_sub_distrib,← mul_sub,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro z _
  simpa only [abs_mul] using abs_sum_le_sum_abs
    (fun u => μ u * (read T (x u) z - read T (y u) z)) univ

lemma compare (x : S → I → UnitBit) (μ : Fin k → S → ℝ) (c : I → UnitBit)
    (a : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i ^ 2 = 1)
    (T : Fin k → Finset I) (hT : ∀ i, (T i).card ≤ s) (ht : 0 < t) :
    ∑ i, a i * tv (mix x (μ i) (T i)) ≤
      Real.sqrt 2 * (𝔼 σ, peak x (rademacherSum μ σ) t) +
      4*Real.sqrt ((s:ℝ)/t) * ∑ u, size (fun i => μ i u) * Real.sqrt (distSq univ (x u) c) := by
  obtain ⟨U,hU,hu⟩ := choose_common a hs T hT ht
  let d (u : S) (i : Fin k) := tv (read (T i) (x u) - read (T i) (mask U (x u) c))
  have hi (i : Fin k) : tv (mix x (μ i) (T i)) ≤
      tv (mix x (μ i) U) + ∑ u, |μ i u| * d u i :=
    (switch_mix x (fun u => mask U (x u) c) (μ i) (T i)).trans
      (add_le_add_left (contract x _ U _ c) _)
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (ha i)).trans ?_
  simp only [mul_add,sum_add_distrib,mul_sum]

  apply add_le_add
  · have hh := schwarz a (fun i => tv (mix x (μ i) U))
    rw [show size a = 1 by simp [size,hs],one_mul] at hh
    exact hh.trans (common_bound x μ hU)
  rw [sum_comm]
  apply sum_le_sum
  intro u _
  have h : size (fun i => a i * d u i) ≤
      4 * Real.sqrt ((s:ℝ)/t) * Real.sqrt (distSq univ (x u) c) := by
    apply size_le (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (distSq_nn _ _ _)]
    norm_num only
    exact freeze_cost a T U (by positivity) hu (x u) c
  have he := schwarz (fun i => |μ i u|) (fun i => a i * d u i)
  rw [show size (fun i => |μ i u|) = size (fun i => μ i u) by simp [size]] at he
  refine le_trans ?_ ((he.trans (mul_le_mul_of_nonneg_left h (size_nn _))).trans_eq (by ring))
  exact sum_le_sum fun i _ => le_of_eq (by ring)


lemma pointwise [Nonempty S] (x : S → I → UnitBit) (μ : Fin k → S → ℝ)
    (ht : 0 < t) :
    size (fun i => peak x (μ i) s) ≤
      Real.sqrt 2 * (𝔼 σ, peak x (rademacherSum μ σ) t) +
      4*Real.sqrt ((s:ℝ)/t) * spread x (fun u => size (fun i => μ i u)) := by
  let m := fun u => size (fun i => μ i u)
  obtain ⟨c,hc⟩ := centre x m (fun _ => size_nn _)
  let z := fun i => peak x (μ i) s
  rcases (size_nn z).eq_or_lt with h|h
  · change size z ≤ _
    rw [← h]
    exact add_nonneg (mul_nonneg (by positivity) (expect_nonneg fun _ _ => peak_nn _ _ _))
      (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  let a := fun i => z i / size z
  have ha (i) : 0 ≤ a i := div_nonneg (peak_nn _ _ _) h.le
  have hs : ∑ i, a i ^ 2 = 1 := by
    simp only [a,div_pow,← sum_div,← size_sq,div_self (by positivity : size z ^ 2 ≠ 0)]
  have he : size z = ∑ i, a i * z i := by
    simp only [a,div_mul_eq_mul_div,← sum_div,← sq,← size_sq]
    field_simp
  have hT (i) := (best x (μ i) s).choose_spec.1
  change size z ≤ _
  rw [he]
  exact (compare x μ c a ha hs _ hT ht).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hc (by positivity)) _)

end Bits

end SharpMetricCotype.Price
