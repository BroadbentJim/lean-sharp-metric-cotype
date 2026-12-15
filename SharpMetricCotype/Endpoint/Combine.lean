import SharpMetricCotype.Endpoint.Piece

/-! Simultaneously taking independent suprema. The functions can be chosen
separately even if the resulting signed test uses the entire tuple. -/
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

open Lower
variable {S : Type} [Fintype S] {k : ℕ}

lemma independent (F : Fin k → Tests S) (μ : Fin k → S → ℝ)
    (t : Fin k → ℝ) (ht : ∀ i, 0 ≤ t i) (s : Finset (Fin k)) (b : ℝ)
    (h : ∀ f : Fin k → S → ℝ, (∀ i, (F i).ok (f i)) →
      ∑ i ∈ s, t i * pair (μ i) (f i) ≤ b) :
    ∑ i ∈ s, t i * (F i).gauge (μ i) ≤ b := by
  induction s using Finset.induction_on generalizing b with
  | empty => simpa using h 0 (fun i => (F i).zero)
  | @insert i s hi ih =>
    rw [sum_insert hi, ← le_sub_iff_add_le]
    have H (g : S → ℝ) (hg : (F i).ok g) :
        t i * pair (μ i) g ≤ b - ∑ j ∈ s, t j * (F j).gauge (μ j) := by
      rw [le_sub_iff_add_le', ← le_sub_iff_add_le]
      apply ih
      intro f hf
      have hp : ∀ j, (F j).ok (Function.update f i g j) := by
        intro j
        by_cases hj : j = i
        · subst j; simpa using hg
        · simpa [hj] using hf j
      have hh := h _ hp
      rw [sum_insert hi, Function.update_self, add_comm, ← le_sub_iff_add_le] at hh
      refine le_trans (le_of_eq (sum_congr rfl ?_)) hh
      intro j hj
      rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
    rcases (ht i).eq_or_lt with he|he
    · simpa only [← he, zero_mul] using H 0 (F i).zero
    rw [mul_comm, ← le_div_iff₀ he]
    apply (F i).least
    intro g hg
    rw [le_div_iff₀ he, mul_comm]
    exact H g hg

def coeff (G : Cube k → S → ℝ) (i : Fin k) (x : S) :=
  𝔼 σ, sign (σ i) * G σ x

lemma combine {F : Fin k → Tests S} {H : Tests S}
    {A b : ℝ} {t : Fin k → ℝ} (ht : ∀ i, 0 ≤ t i) (ha : 0 ≤ A) (μ : Fin k → S → ℝ)
    (lift : ∀ f : Fin k → S → ℝ, (∀ i, (F i).ok (f i)) →
      ∃ G : Cube k → S → ℝ, (∀ σ, H.ok (G σ)) ∧
        ∑ i, pair (μ i) (fun x => t i * f i x - A * coeff G i x) ≤ b) :
    ∑ i, t i * (F i).gauge (μ i) ≤ A * signed μ H.gauge + b := by
  apply independent _ _ _ ht
  intro f hf
  obtain ⟨G,hG,he⟩ := lift f hf
  have hp (i : Fin k) :
      pair (μ i) (fun x => t i * f i x - A * coeff G i x) =
        t i * pair (μ i) (f i) - A * pair (μ i) (coeff G i) := by
    simp only [pair,mul_sum,mul_sub,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [hp] at he
  rw [sum_sub_distrib, ← mul_sum,sub_le_iff_le_add,add_comm] at he
  refine he.trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ ha) _)
  unfold coeff
  rw [← signed_pair]
  exact expect_le_expect fun σ _ => H.le (hG σ)

theorem combine_two {F H : Tests S} {η : ℝ} (hη : 0 < η)
    {t : Fin k → ℝ} (ht : ∀ i, 0 ≤ t i) (μ : Fin k → S → ℝ)
    (lift : ∀ f : Fin k → S → ℝ, (∀ i, F.ok (f i)) →
      ∃ G : Cube k → S → ℝ, (∀ σ, H.ok (G σ)) ∧
        ∀ x, ∑ i, (t i * f i x - liftCost * coeff G i x)^2 ≤ η^2) :
    weighted 2 t μ F.gauge ≤ liftCost * signed μ H.gauge + η * liftCost * signed μ tv := by
  simp only [weighted,div_self (by norm_num : (2:ℝ) ≠ 0),sub_self,add_zero,Real.rpow_one]
  refine combine (F := fun _ => F) ht (Real.exp_pos _).le μ ?_
  intro f hf
  obtain ⟨G,hG,he⟩ := lift f hf
  exact ⟨G,hG,error_pair _ _ hη he⟩


end SharpMetricCotype.Endpoint
