import SharpMetricCotype.Price.Slopes

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Endpoint Lower Filter Topology Real
variable {q C δ : ℝ} {K : ℕ}

/-- For every smaller candidate constant, eventually every permitted even
side has one counterexample working simultaneously for all ternary laws. -/
def excludes (Y : Type) [NormedAddCommGroup Y] (q δ B : ℝ) :=
  ∀ Γ A : ℝ, 0 ≤ Γ → Γ < B → 0 < A → ∀ᶠ n : ℕ in atTop,
    ∀ M : ℕ, ∀ [NeZero M], 2 ∣ M → (M:ℝ) ≤ A*(n:ℝ)^(1/2+δ) →
    ∃ g : Torus n M → Y, ∀ p : (Fin n → Option Bool) → ℝ,
      (∀ u, 0 ≤ p u) → (∑ u, p u = 1) →
      Γ * M * (∑ u, p u * cost q g (ternary M u)) ^ (1/q) < long q g ^ (1/q)

lemma excludes_of_maps {Y : Type} [NormedAddCommGroup Y] {D B : ℝ}
    (hD : 0 < D) (hB : B ≤ 1/(4*D))
    (h : ∀ R : ℝ, 0 < R → ∀ᶠ n : ℕ in atTop, ∃ b : ℕ,
      0 < b ∧ R*(n:ℝ)^(1/2+δ) ≤ b ∧
      ∀ (M : ℕ) [NeZero M], 2 ∣ M → ∃ g : Torus n M → Y, rejects q D b g) :
    excludes Y q δ B := by
  intro Γ A hg hΓ hA
  have ht := (lt_div_iff₀ (by positivity)).mp (hΓ.trans_le hB)
  let ε := (1-Γ*(4*D))/(1+Γ*D)
  have he : 0 < ε := div_pos (by linarith) (by positivity)
  have hs : Γ*D*(4+ε) < 1 := by
    have hh : ε*(1+Γ*D) = 1-Γ*(4*D) := div_mul_cancel₀ _ (by positivity)
    linarith
  filter_upwards [h (A/ε) (by positivity)] with n hn
  obtain ⟨b,hb,hb',hu⟩ := hn
  intro M _ hm hm'
  obtain ⟨g,hw⟩ := hu M hm
  have hl : (M:ℝ)/b ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div,div_le_iff₀ he] at hb'
    linarith
  refine ⟨g,fun p hp hp' => lt_of_not_ge fun h' => ?_⟩
  exact hs.not_ge ((hw Γ hg p hp hp' h').trans
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))

open NormedSpace

theorem two_laws (hc : sqrt 2 < C) :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
      (_ : TopologicalSpace.SeparableSpace Y),
      Function.Surjective (inclusionInDoubleDual ℝ Y) ∧ First Y 2 C ∧
      ∀ δ : ℝ, 0 < δ → excludes Y 2 δ ((C/sqrt 2)^depth δ/44) := by
  obtain ⟨Y,g,m,a,s,hr,ht,hw⟩ := two_witness hc
  have hp := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).trans hc
  have hl : 0 < sqrt 2/C := by positivity
  refine ⟨Y,g,m,a,s,hr,ht,fun δ hd =>
    excludes_of_maps (D:=11*(sqrt 2/C)^depth δ) (by positivity) ?_ ?_⟩
  · rw [div_pow,div_pow]
    field_simp
    norm_num
  intro R hR
  filter_upwards [Two.eventual_fit hl ((div_lt_one hp).mpr hc) (depth_pos hd) hd
    (depth_strict hd) hR] with n hn
  obtain ⟨b,hn,hb,hs,ha,hf⟩ := hn
  exact ⟨b,hb,ha,hw n _ b hn (depth_pos hd) hs hf⟩

theorem higher_laws (hq : 2 < q) (hc : 2*liftCost < C) :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
      (_ : TopologicalSpace.SeparableSpace Y),
      Function.Surjective (inclusionInDoubleDual ℝ Y) ∧ First Y q C ∧
      ∀ K : ℕ, 0 < K → ∀ δ : ℝ, 0 < δ → δ < (design hq).δ K →
        excludes Y q δ (prefactor q C * ratio C^K) := by
  obtain ⟨Y,g,m,a,s,hr,ht,hw⟩ := higher_witness hq hc
  refine ⟨Y,g,m,a,s,hr,ht,fun K hk δ _ hd => ?_⟩
  have h := higher_comparison hq hc K
  refine excludes_of_maps h.1 h.2 (fun R _ => ?_)
  have hu := (tendsto_rpow_atTop (sub_pos.mpr hd)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,hu.eventually (eventually_ge_atTop R),
    hw K hk] with n hn hR hh
  obtain ⟨b,hb,hl,hs⟩ := hh
  refine ⟨b,hb,le_trans (mul_le_mul_of_nonneg_right hR (by positivity)) ?_,hs⟩
  change (n:ℝ)^((design hq).δ K-δ)*(n:ℝ)^(1/2+δ) ≤ _
  rw [← Real.rpow_add (by positivity),show (design hq).δ K-δ+(1/2+δ) =
    1/2+(design hq).δ K by ring]
  exact hl

end SharpMetricCotype.Price
