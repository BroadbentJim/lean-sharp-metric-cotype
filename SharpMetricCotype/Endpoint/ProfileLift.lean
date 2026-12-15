import SharpMetricCotype.Endpoint.Integrate

/-! A single interface for the early and late signed lifts.
For late levels the error coefficient is zero. -/
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

open Lower
namespace Profile
variable {S : Type} [Fintype S] {k : ℕ} {t : Fin k → ℝ} {q α s A D b : ℝ}
   {P H E : Profile S}

def Lift (P H E : Profile S) (A b s u : ℝ) : Prop :=
  ∀ (k : ℕ) (t : Fin k → ℝ), (∀ i, 0 ≤ t i) → ∑ i, t i ^ 2 = 1 →
  ∀ f : Fin k → S → ℝ, (∀ i, (P.test (u*t i)).ok (f i)) →
    ∃ G : Cube k → S → ℝ, (∀ σ, (H.test u).ok (G σ)) ∧
      ∀ i, ∃ e, (E.test (u*(t i*s))).ok e ∧
        ∀ x, t i * f i x - A * coeff G i x = b * t i * e x

lemma one {u : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b) (ht : ∀ i, 0 ≤ t i)
    (hts : ∑ i, t i ^ 2 = 1) (μ : Fin k → S → ℝ) (h : Lift P H E A b s u) :
    P.tuple t μ 1 u ≤ A * H.average μ u + b * E.tuple t μ s u := by
  simp only [tuple,value,mul_one]
  refine combine (F := fun i => P.test (u*t i)) ht hA μ ?_
  intro f hf
  obtain ⟨G,hG,he⟩ := h k t ht hts f hf
  refine ⟨G,hG,?_⟩
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨e,hok,heq⟩ := he i
  simp_rw [heq]
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((E.test _).le hok) (mul_nonneg hb (ht i)))
  simp only [pair,mul_sum]
  exact sum_le_sum fun _ _ => le_of_eq (by ring)

lemma late (ha : 0 < 1-2/q) (hA : 0 ≤ A)
    (ht : ∀ i, 0 ≤ t i) (hts : ∑ i, t i ^ 2 = 1) (μ : Fin k → S → ℝ)
    (h : ∀ u, 0 < u → Lift P H E A 0 1 u) :
    weighted q t μ (P.level (1-2/q)) ≤ A * signed μ (H.level (1-2/q)) := by
  have hi := P.integrate (H := H) (E := E) (b := 0) (c := 0) (A := A)
    ha zero_lt_one zero_lt_one ht μ
  simp only [zero_mul,add_zero] at hi
  apply hi
  intro u hu
  simpa using one hA le_rfl ht hts μ (h u hu)

lemma early (ha : 0 < 1-2/q) (hA : 0 ≤ A) (hb : 0 ≤ b) (hs : 0 < s) (hD : 0 < D)
    (ht : ∀ i, 0 ≤ t i) (hts : ∑ i, t i ^ 2 = 1) (μ : Fin k → S → ℝ)
    (h : ∀ u, 0 < u → u ≤ D → Lift P H E A b s u) :
    weighted q t μ (P.level (1-2/q)) ≤ A * signed μ (H.level (1-2/q)) +
      (b * (s^(1-2/q) * weighted q t μ (E.level (1-2/q))) +
      (liftCost * signed μ tv) * (D^(-(1-2/q))/(1-2/q))) := by
  apply P.integrate ha hs hD ht μ
  intro u hu
  have hc := liftCost_pos
  have hw : 0 ≤ signed μ tv := expect_nonneg fun _ _ => tv_nn _
  by_cases hd : u ≤ D
  · refine (one hA hb ht hts μ (h u hu hd)).trans ?_
    refine add_le_add le_rfl (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hc.le hw) ?_))
    unfold tail; split <;> norm_num
  rw [tail,ite_eq_left (le_of_not_ge hd),mul_one]
  have hr : 0 ≤ H.average μ u := expect_nonneg fun _ _ => (H.test u).nonneg _
  have he : 0 ≤ E.tuple t μ s u :=
    sum_nonneg fun i _ => mul_nonneg (ht i) ((E.test _).nonneg _)
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hA hr))
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hb he))
  refine le_trans ?_ (tv_weight μ t hts.le)
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((P.test _).upper _) (ht i)

end Profile

end SharpMetricCotype.Endpoint
