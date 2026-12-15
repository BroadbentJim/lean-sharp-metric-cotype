import SharpMetricCotype.Gaussian.Weights
import SharpMetricCotype.Gaussian.Translation
noncomputable section
open Finset Real MeasureTheory
open scoped BigOperators Topology
namespace SharpMetricCotype.Gaussian
open Endpoint
variable {I : Type} [Fintype I] {J : Type} [Fintype J] {τ L r s t δ η n : ℝ}


variable {S : J → ℕ} {T R : J → ℝ} [DecidableEq J]

/-- Observation lemma for arbitrary finite coordinate and block sets.
The same scores work at both intercepts. The supremum is the maximum
on a fixed nonempty finite list and is inside the Gaussian integral.
The setup records the inequalities used from the scale schedule. -/
theorem observation (h : Setup I J n L η δ S T R) :
    ∃ H : ℝ → (I → ℝ) → (J → I → ℝ) → ℝ,
      (∀ w y, 0 < H 1 w y → H 2 w y = 1) ∧
      ∀ u ∈ Set.Icc (1:ℝ) 2,
        Measurable (Function.uncurry (H u)) ∧
        (∀ w y, H u w y ∈ Set.Icc (0:ℝ) 1) ∧
        (∀ y, H u 0 y = 1) ∧
        (∀ w y, 0 < H u w y → ∀ j,
          (univ.filter fun i => T j < |w i|).card < S j) ∧
        ∀ (C : Finset (I → ℝ)), C.Nonempty → (C.card:ℝ) ≤ n^2 →
        ∀ (x v : I → ℝ), ‖v‖ ≤ δ → size v ≤ 2 → ∀ M : Finset J,
          L^2*(∫ y, ⨆ c : C, |H u (x-c.val) (shift M v y) -
            H u (x+v-c.val) y| ∂law I R) ≤ 12*(δ*(η+∑ j ∈ Mᶜ, L^2/T j)) := by
  let p := fun j => Classical.choice (h.family j)
  refine ⟨height p,support p,fun u hu => ⟨measurable_height p u,height_range p u,
    height_zero p hu.1,fun _ _ => good p,?_⟩⟩
  intro C hc hn x v hv he M
  have ht := h.estimate p M (fun c => x-c) v hv he hu.2 C hc hn
  simp_rw [add_sub_right_comm x v]
  exact ht

end SharpMetricCotype.Gaussian
