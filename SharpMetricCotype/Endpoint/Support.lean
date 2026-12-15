import SharpMetricCotype.Endpoint.Signs
import SharpMetricCotype.FiniteModel

/-! Test families need neither a compact parametrisation nor a maximiser. -/
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

open Lower
variable {S : Type} [Fintype S]

structure Tests (S : Type) where
  ok : (S → ℝ) → Prop
  zero : ok 0
  neg : ∀ {f}, ok f → ok (-f)
  bound : ∀ {f}, ok f → ∀ x, |f x| ≤ 1

namespace Tests
variable (F : Tests S)
def gauge (μ : S → ℝ) := sSup (pair μ '' {f | F.ok f})

theorem le {μ f : S → ℝ} (h : F.ok f) : pair μ f ≤ F.gauge μ := by
  apply le_csSup _ (Set.mem_image_of_mem _ h)
  refine ⟨tv μ, ?_⟩
  rintro _ ⟨g,hg,rfl⟩
  simpa using tv_pair μ g (F.bound hg)

theorem least {μ : S → ℝ} {b : ℝ} (h : ∀ f, F.ok f → pair μ f ≤ b) : F.gauge μ ≤ b := by
  apply csSup_le (Set.Nonempty.image _ ⟨0,F.zero⟩)
  rintro _ ⟨g,hg,rfl⟩
  exact h g hg

theorem nonneg (μ : S → ℝ) : 0 ≤ F.gauge μ := by
  simpa [pair] using F.le (μ := μ) F.zero

theorem upper (μ : S → ℝ) : F.gauge μ ≤ tv μ := by
  apply F.least
  intro f hf
  simpa using tv_pair μ f (F.bound hf)

theorem abs_le {μ f : S → ℝ} (h : F.ok f) : |pair μ f| ≤ F.gauge μ := by
  have hh : pair μ (-f) = -pair μ f := by simp [pair, mul_neg]
  exact _root_.abs_le.mpr ⟨neg_le.mp (hh ▸ F.le (μ := μ) (F.neg h)), F.le h⟩

theorem add (μ ν : S → ℝ) : F.gauge (μ+ν) ≤ F.gauge μ + F.gauge ν := by
  apply F.least
  intro f hf
  simpa [pair,add_mul,sum_add_distrib] using add_le_add (F.le (μ := μ) hf) (F.le (μ := ν) hf)

theorem smul_le (c : ℝ) (μ : S → ℝ) : F.gauge (c • μ) ≤ |c| * F.gauge μ := by
  apply F.least
  intro f hf
  rw [show pair (c • μ) f = c * pair μ f by simp [pair, mul_sum, mul_assoc]]
  exact (le_abs_self _).trans ((abs_mul c _).le.trans
    (mul_le_mul_of_nonneg_left (F.abs_le hf) (abs_nonneg _)))

theorem smul (c : ℝ) (μ : S → ℝ) : F.gauge (c • μ) = |c| * F.gauge μ := by
  refine le_antisymm (F.smul_le c μ) ?_
  by_cases h : c = 0
  · simpa [h] using F.nonneg (0 : S → ℝ)
  have hi := F.smul_le c⁻¹ (c • μ)
  rw [inv_smul_smul₀ h, abs_inv, inv_mul_eq_div] at hi
  rw [mul_comm]
  exact (le_div_iff₀ (abs_pos.mpr h)).mp hi

theorem delta_le {x y : S} {b : ℝ} (h : ∀ f, F.ok f → f x - f y ≤ b) :
    F.gauge (delta x - delta y) ≤ b := by
  apply F.least
  intro f hf
  rw [pair_delta]
  exact h f hf

theorem delta_ge {x y : S} {f : S → ℝ} (h : F.ok f) :
    f x - f y ≤ F.gauge (delta x - delta y) := by
  rw [← pair_delta]
  exact F.le h

end Tests

end SharpMetricCotype.Endpoint
