import SharpMetricCotype.Endpoint.Profiles

/-! A scale change for both the input and the smoothing error. -/
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

open MeasureTheory Lower
namespace Profile

variable {S : Type} [Fintype S] {k : ℕ} {t : Fin k → ℝ} {q α s A D : ℝ}
variable (P : Profile S)

def tuple (t : Fin k → ℝ) (μ : Fin k → S → ℝ) (s u : ℝ) :=
  ∑ i, t i * P.value (μ i) (u * (t i * s))

lemma tuple_int (ha : 0 < α) (hs : 0 < s) (ht : ∀ i, 0 ≤ t i)
    (μ : Fin k → S → ℝ) :
    IntegrableOn (fun u => density α u * P.tuple t μ s u) (Set.Ioi 0) := by
  simp only [tuple,mul_sum,mul_left_comm (density α _) (t _)]
  exact integrable_finsetSum _ fun i _ => (P.int ha (mul_nonneg (ht i) hs.le) (μ i)).const_mul _

lemma tuple_mass (ha : 0 < 1-2/q) (hs : 0 < s) (ht : ∀ i, 0 ≤ t i)
    (μ : Fin k → S → ℝ) :
    mass (1-2/q) (P.tuple t μ s) = s^(1-2/q) * weighted q t μ (P.level (1-2/q)) := by
  let α := 1-2/q
  have h (i : Fin k) (_ : i ∈ univ) :
      IntegrableOn (fun u => t i * (density α u * P.value (μ i) (u * (t i * s)))) (Set.Ioi 0) :=
    (P.int ha (mul_nonneg (ht i) hs.le) (μ i)).const_mul _
  simp only [mass,tuple,mul_sum,mul_left_comm (density _ _) (t _)]
  rw [integral_finsetSum _ h,weighted,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]
  rcases (ht i).eq_or_lt with hi|hi
  · rw [← hi,Real.zero_rpow (by linarith : 1 + (1-2/q) ≠ 0)]; ring
  have he := mass_scale α (mul_pos hi hs) (P.value (μ i))
  unfold mass at he
  rw [he,Real.mul_rpow hi.le hs.le,Real.rpow_add hi,Real.rpow_one]
  unfold level mass α
  ring

def average (μ : Fin k → S → ℝ) (u : ℝ) := signed μ (P.test u).gauge

lemma average_int (ha : 0 < α) (μ : Fin k → S → ℝ) :
    IntegrableOn (fun u => density α u * P.average μ u) (Set.Ioi 0) := by
  simp only [average,signed,expect_eq_sum_div_card,← mul_div_assoc,mul_sum]
  exact (integrable_finsetSum _ fun σ _ => P.integrable ha (rademacherSum μ σ)).div_const _

lemma average_mass (ha : 0 < α) (μ : Fin k → S → ℝ) :
    mass α (P.average μ) = signed μ (P.level α) := by
  simp only [average,signed,expect_eq_sum_div_card,mass,← mul_div_assoc,mul_sum]
  rw [integral_div]
  exact congrArg (· / _) (integral_finsetSum univ (fun σ _ => P.integrable ha (rademacherSum μ σ)))

variable {H E : Profile S} {b c : ℝ}

lemma integrate (ha : 0 < 1-2/q) (hs : 0 < s) (hD : 0 < D) (ht : ∀ i, 0 ≤ t i)
    (μ : Fin k → S → ℝ)
    (h : ∀ u, 0 < u → P.tuple t μ 1 u ≤
      A * H.average μ u + (b * E.tuple t μ s u + c * tail D u)) :
    weighted q t μ (P.level (1-2/q)) ≤ A * signed μ (H.level (1-2/q)) +
      (b * (s^(1-2/q) * weighted q t μ (E.level (1-2/q))) + c * (D^(-(1-2/q))/(1-2/q))) := by
  have hf := (H.average_int ha μ).const_mul A
  have hg := (E.tuple_int ha hs ht μ).const_mul b
  have hk := (tail_int ha hD).const_mul c
  have hgk : Integrable (fun u => b * (density (1-2/q) u * E.tuple t μ s u) +
      c * (density (1-2/q) u * tail D u)) (volume.restrict (Set.Ioi 0)) := hg.add hk
  have hi := integral_mono_ae (P.tuple_int ha zero_lt_one ht μ) (hf.add hgk)
  simp only [Pi.add_apply] at hi
  rw [integral_add hf hgk,integral_add hg hk, integral_const_mul,integral_const_mul,
    integral_const_mul] at hi
  have hl := P.tuple_mass ha zero_lt_one ht μ
  rw [Real.one_rpow,one_mul] at hl
  rw [← hl,← H.average_mass ha μ, ← E.tuple_mass ha hs ht μ,← tail_mass ha hD]
  apply hi
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with u hu
  refine (mul_le_mul_of_nonneg_left (h u hu) (density_nn _ hu)).trans_eq ?_
  simp only [Pi.add_apply]
  ring

end Profile

end SharpMetricCotype.Endpoint
