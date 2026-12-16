import SharpMetricCotype.Price.Laws
import SharpMetricCotype.Price.Steps

/-!
Explicit obstructions at a prescribed side prefactor.

At two the prefactor in Price.excludes is arbitrary. Above two we fix
the prefactor at 4 and work at the boundary exponent δ_K itself by using
the rounded witness before passing to a smaller exponent.
-/

open Enflo Finset Filter Real
open SharpMetricCotype SharpMetricCotype.Price SharpMetricCotype.Endpoint
noncomputable section
namespace SharpMetricCotype.Price.FixedSide

theorem atTwo :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
      (_ : TopologicalSpace.SeparableSpace Y),
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y) ∧ First Y 2 (2*sqrt 2) ∧
      ∀ K : ℕ, 0 < K → excludes Y 2 (1/(2*K)) (2^K/44) := by
  have h : sqrt 2 < 2 * sqrt 2 := by linarith [sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)]
  obtain ⟨Y,g,m,a,s,hr,ht,hw⟩ := two_laws h
  refine ⟨Y,g,m,a,s,hr,ht,fun K hk => ?_⟩
  have he : depth (1/(2*K)) = K := by
    rw [depth,show 1 / (2 * (1 / (2 * (K:ℝ)))) = K by field_simp,Nat.ceil_natCast]
  have hf := hw (1/(2*K)) (by positivity)
  rw [he,mul_div_cancel_right₀ _ (by positivity : sqrt 2 ≠ 0)] at hf
  exact hf

theorem above {q : ℝ} (hq : 2 < q) :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
      (_ : TopologicalSpace.SeparableSpace Y),
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y) ∧
      First Y q (4*sqrt (exp 1)) ∧
      ∀ K : ℕ, 0 < K → ∀ᶠ n : ℕ in atTop,
        ∀ (M : ℕ) [NeZero M], 2 ∣ M → (M:ℝ) ≤ 4*(n:ℝ)^(1/2+min (1-2/q) (2/q)/(128*(1+q/2)^K)) →
          ∃ g : Torus n M → Y, ∀ Γ : ℝ, 0 ≤ Γ →
            ∀ p : (Fin n → Option Bool) → ℝ, (∀ u, 0 ≤ p u) → (∑ u, p u = 1) →
              long q g ^ (1/q) ≤ Γ*M*(∑ u, p u * cost q g (ternary M u)) ^ (1/q) →
              (2/q)*2^K/256 ≤ Γ := by
  have hl := liftCost_pos
  let C := 4*liftCost
  have hc : 2*liftCost < C := by unfold C; linarith
  obtain ⟨Y,g,m,a,s,hr,ht,hw⟩ := higher_witness hq hc
  rw [← liftCost_sqrt]
  refine ⟨Y,g,m,a,s,hr,ht,fun K hk => ?_⟩
  let D := (design hq).target K (liftCost/C) (Price.slope C K)
  have hh := higher_comparison hq hc K
  have hd : 0 < D := hh.1
  have he : Price.ratio C = 2 := by unfold Price.ratio C; field_simp; ring
  have h0 : liftCost/C = 1/4 := by unfold C; field_simp
  have hp : 2*((2/q)*2^K/256) ≤ prefactor q C * Price.ratio C^K := by
    rw [prefactor,he,h0,show (2:ℝ)-1=1 by norm_num,Real.exp_neg]
    have hqp : 0 < q := by linarith
    field_simp
    linarith [Real.exp_one_lt_d9]
  have h1 : (2/q)*2^K/256 ≤ 1/(8*D) := by
    have h2 : 2*((2/q)*2^K/256) ≤ 1/(4*D) := hp.trans hh.2
    rw [le_div_iff₀ (by positivity)] at h2 ⊢
    linarith only [h2]
  filter_upwards [hw K hk] with n hn
  obtain ⟨b,hb,hs,hf⟩ := hn
  rw [Design.δ,Design.margin,design_rho,design_base] at hs
  intro M _ hm hM
  obtain ⟨f,hrg⟩ := hf M hm
  refine ⟨f,fun Γ hΓ p hp ht hx => h1.trans ?_⟩
  change (n:ℝ)^(1/2+min (1-2/q) (2/q)/(128*(1+q/2)^K)) ≤ b at hs
  have h2 : (M:ℝ)/b ≤ 4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h3 : 1 ≤ Γ*D*(4+(M:ℝ)/b) := hrg Γ hΓ p hp ht hx
  rw [div_le_iff₀ (by positivity)]
  linarith only [h3,mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ Γ*D)]
end SharpMetricCotype.Price.FixedSide
