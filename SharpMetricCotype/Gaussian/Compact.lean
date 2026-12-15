import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
noncomputable section
open Finset Real MeasureTheory
open scoped BigOperators Topology
namespace SharpMetricCotype.Gaussian
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem hull_compact {K : Set E} (hk : IsCompact K) : IsCompact (convexHull ℝ K) := by
  classical
  let W (n : ℕ) := {w : Fin n → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  let A (n : ℕ) := ↥(W n) × (Fin n → K)
  let mix (n : ℕ) (p : A n) := ∑ i, p.1.val i • (p.2 i).val
  let N := Module.finrank ℝ E + 1
  have he : convexHull ℝ K = ⋃ n ∈ Set.Iic N, Set.range (mix n) := by
    ext x
    simp only [Set.mem_iUnion,Set.mem_Iic,Set.mem_range]
    constructor
    · intro hx
      obtain ⟨ι,hi,z,w,hz,ha,hw,hu,he⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let e := (Fintype.equivFin ι).symm
      refine ⟨Fintype.card ι,ha.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) _),⟨⟨fun i => w (e i),fun i => (hw _).le,
        (Equiv.sum_comp e w).trans hu⟩,fun i => ⟨z (e i),hz (Set.mem_range_self _)⟩⟩,?_⟩
      exact (Equiv.sum_comp e (fun i => w i • z i)).trans he
    rintro ⟨n,_,p,rfl⟩
    exact mem_convexHull_iff_exists_fintype.mpr ⟨Fin n,inferInstance,p.1.val,
      fun i => (p.2 i).val,p.1.property.1,p.1.property.2,fun i => (p.2 i).property,rfl⟩
  rw [he]
  refine (Set.finite_Iic N).isCompact_biUnion fun n _ => ?_
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have hw : IsCompact (W n) := by
    apply (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).of_isClosed_subset
    · exact (isClosed_le continuous_const continuous_id).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
    intro w h
    exact ⟨h.1,fun i => (single_le_sum (f := w) (fun j _ => h.1 j) (mem_univ i)).trans_eq h.2⟩
  have : CompactSpace (W n) := isCompact_iff_compactSpace.mp hw
  apply isCompact_range
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))

end SharpMetricCotype.Gaussian
