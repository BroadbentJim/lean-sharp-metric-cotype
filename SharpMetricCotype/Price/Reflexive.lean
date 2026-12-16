import SharpMetricCotype.Price.Truncate
import Mathlib.Analysis.Normed.Module.DoubleDual

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Filter Topology NormedSpace
open scoped ENNReal
namespace SumSpace
variable {I : Type} [DecidableEq I] {E : I → Type} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable [∀ i, FiniteDimensional ℝ (E i)]

omit [DecidableEq I] in
theorem coordinate (z : StrongDual ℝ (StrongDual ℝ (lp E p))) (i : I) :
    ∃ u : E i, ∀ f : StrongDual ℝ (E i), f u = z (f.comp (lp.evalCLM ℝ E p i)) := by
  let g : Module.Dual ℝ (Module.Dual ℝ (E i)) :=
    { toFun := fun h => z ((LinearMap.toContinuousLinearMap h).comp (lp.evalCLM ℝ E p i))
      map_add' := by
        intro a b
        rw [← map_add]
        rfl
      map_smul' := by
        intro a b
        rw [RingHom.id_apply,← map_smul]
        rfl }
  obtain ⟨u,hu⟩ := (Module.evalEquiv ℝ (E i)).surjective g
  exact ⟨u,fun f => congrArg (fun h : Module.Dual ℝ (Module.Dual ℝ (E i)) =>
    h f.toLinearMap) hu⟩

omit [DecidableEq I] in
theorem reflexive (hp : 2 ≤ p.toReal) :
    Function.Surjective (inclusionInDoubleDual ℝ (lp E p)) := by
  classical
  have hp' : 0 < p.toReal := by linarith
  intro z
  choose x hx using coordinate z
  let X (s : Finset I) := ∑ i ∈ s, lp.single p i (x i)
  have he (s : Finset I) (f : StrongDual ℝ (lp E p)) : f (X s) = z (f.comp (cut s)) := by
    let g (i : I) := f.comp (lp.singleContinuousLinearMap ℝ E p i)
    have h : f.comp (cut s) = ∑ i ∈ s, (g i).comp (lp.evalCLM ℝ E p i) := by
      ext u
      rw [ContinuousLinearMap.comp_apply,cut_apply,map_sum,sum_apply]
      rfl
    rw [h,map_sum]
    rw [map_sum]
    exact sum_congr rfl fun i _ => hx i (g i)
  have hb (s : Finset I) : ‖X s‖ ≤ ‖z‖ := by
    obtain ⟨f,hf,hx'⟩ := exists_dual_vector'' ℝ (X s)
    have hf' : ‖f.comp (cut s)‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro y
      rw [ContinuousLinearMap.comp_apply,one_mul]
      exact (f.le_of_opNorm_le hf _).trans ((one_mul _).trans_le (cut_norm hp' s y))
    change f (X s) = ‖X s‖ at hx'
    rw [← hx',he]
    exact (le_abs_self _).trans ((z.le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hf'))
  have hm : Memℓp x p := by
    apply (memℓp_gen_iff hp').mpr
    apply summable_of_sum_le (fun _ => by positivity) (c:=‖z‖^p.toReal)
    intro s
    rw [← lp.norm_sum_single hp']
    exact Real.rpow_le_rpow (norm_nonneg _) (hb s) hp'.le
  let y : lp E p := ⟨x,hm⟩
  refine ⟨y,?_⟩
  ext f
  change f y = z f
  refine tendsto_nhds_unique ((f.continuous.tendsto y).comp (strong hp' y)) ?_
  have ht := (z.continuous.tendsto f).comp (dual_strong hp f)
  refine ht.congr (fun s => ?_)
  simp only [Function.comp_apply,cut_apply]
  exact (he s f).symm


omit [DecidableEq I] in
theorem separable [Countable I] (hp : 0 < p.toReal) :
    TopologicalSpace.SeparableSpace (lp E p) := by
  classical
  let S := ⋃ i, Set.range (lp.singleContinuousLinearMap ℝ E p i)
  have hs : TopologicalSpace.IsSeparable S := by
    apply TopologicalSpace.IsSeparable.iUnion
    intro i
    have hi : TopologicalSpace.IsSeparable (Set.univ : Set (E i)) :=
      TopologicalSpace.isSeparable_univ_iff.mpr inferInstance
    simpa only [Set.image_univ] using hi.image (lp.singleContinuousLinearMap ℝ E p i).continuous
  let V := Submodule.span ℝ S
  have ht : closure (V : Set (lp E p)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    refine mem_closure_of_tendsto (strong hp x) (Eventually.of_forall fun s => ?_)
    rw [cut_apply]
    apply V.sum_mem
    intro i _
    exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨i,Set.mem_range_self (x i)⟩)
  have h : TopologicalSpace.IsSeparable (closure (V : Set (lp E p))) := hs.span.closure
  rw [ht] at h
  exact TopologicalSpace.isSeparable_univ_iff.mp h

end SumSpace

end SharpMetricCotype.Price
