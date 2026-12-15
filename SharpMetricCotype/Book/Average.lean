import SharpMetricCotype.Ranks.Law
import SharpMetricCotype.Combination.Budget
import SharpMetricCotype.Combination.Product

/-! Expectations on Borel fields. We extend integration algebraically to use
linear identities on the ambient vector space of all functions. The extension
is used for algebra only. Every field submitted as a test and every comparison
majorant is integrable under the original law. -/
noncomputable section
open Finset Enflo Real MeasureTheory
open scoped BigOperators
namespace SharpMetricCotype.Book
open Endpoint Lower Transport

structure Average (Ω : Type) [MeasurableSpace Ω] where
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  av : (Ω → ℝ) →ₗ[ℝ] ℝ
  eq : ∀ {f}, Integrable f μ → av f = ∫ y, f y ∂μ

attribute [instance] Average.prob
namespace Average
variable {Ω : Type} [MeasurableSpace Ω]
def ofLaw (ν : Measure Ω) [IsProbabilityMeasure ν] : Average Ω := by
  let V : Submodule ℝ (Ω → ℝ) := {
    carrier := {f | Integrable f ν}
    add_mem' := fun {f g} hf hg => Integrable.add hf hg
    zero_mem' := integrable_zero _ _ _
    smul_mem' := fun c f hf => Integrable.const_mul hf c }
  let A : V →ₗ[ℝ] ℝ := {
    toFun := fun f => ∫ y, f.val y ∂ν
    map_add' := fun f g => integral_add f.property g.property
    map_smul' := fun c f => integral_const_mul c f.val }
  exact ⟨ν,inferInstance,A.exists_extend.choose,fun {f} hf =>
    LinearMap.congr_fun A.exists_extend.choose_spec (⟨f,hf⟩ : V)⟩

variable (a : Average Ω)
lemma const (c : ℝ) : a.av (fun _ => c) = c := by
  rw [a.eq (integrable_const _)]
  simp
lemma mul (c : ℝ) (f : Ω → ℝ) : a.av (fun y => c*f y) = c*a.av f :=
  map_smul a.av c f
lemma add (f g : Ω → ℝ) : a.av (fun y => f y + g y) = a.av f + a.av g :=
  map_add a.av f g
lemma sub (f g : Ω → ℝ) : a.av (fun y => f y - g y) = a.av f - a.av g :=
  map_sub a.av f g
lemma sum {ι : Type} (s : Finset ι) (f : ι → Ω → ℝ) :
    a.av (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, a.av (f i) := by
  rw [← map_sum];congr;ext;simp

lemma major {f g : Ω → ℝ} (hf : Integrable f a.μ) (hg : Integrable g a.μ)
    (h : ∀ y, |f y| ≤ g y) : |a.av f| ≤ a.av g := by
  rw [a.eq hf,a.eq hg,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm f).trans (integral_mono hf.norm hg h)
lemma bound {f : Ω → ℝ} {c : ℝ} (hf : Measurable f) (h : ∀ y, |f y| ≤ c) :
    |a.av f| ≤ c :=
  (a.major (Ranks.bounded _ hf h) (integrable_const c) h).trans_eq (a.const c)
end Average

end SharpMetricCotype.Book
