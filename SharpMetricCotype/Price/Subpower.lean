import SharpMetricCotype.Price.Witness

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Real Filter NormedSpace Endpoint

def fails {Y : Type} [NormedAddCommGroup Y] (n M : ℕ) [NeZero M] (Γ : ℝ) :=
  ∃ g : Torus n M → Y, ∀ p : (Fin n → Option Bool) → ℝ,
    (∀ u, 0 ≤ p u) → (∑ u, p u = 1) →
    Γ * M * (∑ u, p u * cost 2 g (ternary M u)) ^ (1/(2:ℝ)) < long 2 g ^ (1/(2:ℝ))

/-- The same space excludes every fixed constant even with a small positive
power of slack. The function is chosen before the probability weights. -/
theorem no_subpower {C : ℝ} (hc : sqrt 2 < C) :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
      (_ : TopologicalSpace.SeparableSpace Y),
      Function.Surjective (inclusionInDoubleDual ℝ Y) ∧ First Y 2 C ∧
      ∀ Γ : ℝ, 0 ≤ Γ → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
        ∀ (M : ℕ) [NeZero M], 2 ∣ M → (M:ℝ) ≤ (n:ℝ)^(1/2+δ) → fails (Y:=Y) n M Γ := by
  obtain ⟨Y,g,m,a,s,hr,ht,hw⟩ := two_witness hc
  refine ⟨Y,g,m,a,s,hr,ht,fun Γ hΓ => ?_⟩
  have hp := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).trans hc
  let l := sqrt 2/C
  have hl : 0 < l := by unfold l; positivity
  have hu : l < 1 := (div_lt_one hp).mpr hc
  have lim : Tendsto (fun K : ℕ => Γ*(11*l^K)*5) atTop (nhds 0) := by
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one hl.le hu).const_mul 11).const_mul Γ).mul_const 5
  obtain ⟨K,hk,hk'⟩ := ((eventually_gt_atTop 0).and (lim.eventually (gt_mem_nhds zero_lt_one))).exists
  let δ := 1/(2*(K:ℝ))
  have hd : 0 < δ := by unfold δ; positivity
  have hh : 2*δ*((K-1:ℕ):ℝ) < 1 := by
    rw [Nat.cast_sub hk,Nat.cast_one]
    unfold δ
    field_simp
    linarith
  refine ⟨δ,hd,?_⟩
  filter_upwards [Two.eventual_fit hl hu hk hd hh zero_lt_one] with n h
  obtain ⟨b,hn,hb,hs,he,hf⟩ := h
  rw [one_mul] at he
  intro M _ hM hm
  obtain ⟨f,ha⟩ := hw n K b hn hk hs hf M hM
  refine ⟨f,fun p h1 h2 => lt_of_not_ge fun h3 => ?_⟩
  have h4 := ha Γ hΓ p h1 h2 h3
  have h5 := (div_le_one (by positivity : 0 < (b:ℝ))).mpr (hm.trans he)
  exact hk'.not_ge (h4.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))

end SharpMetricCotype.Price
