module

public import SharpMetricCotype.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace

@[expose] public section
/-! Stability under ℓq sums and passage to a separable closed span. -/
noncomputable section
namespace SharpMetricCotype.Lower
open Finset Enflo
open scoped BigOperators ENNReal
variable {q C : ℝ} {ι : Type} {E : ι → Type}
  [∀ i, NormedAddCommGroup (E i)] {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem lp_signed {n : ℕ} (v : Fin n → lp E p) (ε : Cube n) (i : ι) :
    (rademacherSum v ε) i = rademacherSum (fun j => (v j) i) ε := by
  erw [rademacherSum, lp.coeFn_sum, Finset.sum_apply, rademacherSum]
  apply sum_congr rfl
  intro j _
  split <;> rfl

theorem lp_cotype (hq : 0 < q) (hp : p.toReal = q) (hC : 0 ≤ C)
    (hc : ∀ i, HasCotype (E i) q C) : HasCotype (lp E p) q C := by
  intro n v
  have hs (x : lp E p) : HasSum (fun i => ‖x i‖ ^ q) (‖x‖ ^ q) := by
    rw [← hp]
    exact lp.hasSum_norm (hp.symm ▸ hq) x
  have hl : HasSum (fun i => ∑ j, ‖v j i‖ ^ q) (∑ j, ‖v j‖ ^ q) :=
    hasSum_sum (fun j _ => hs (v j))
  have hr : HasSum (fun i => C^q * 𝔼 ε, ‖(rademacherSum v ε) i‖ ^ q)
      (C^q * 𝔼 ε, ‖rademacherSum v ε‖ ^ q) := by
    simp only [expect_eq_sum_div_card]
    exact ((hasSum_sum (fun ε _ => hs (rademacherSum v ε))).div_const _).mul_left _
  have hm := hasSum_le (fun i => by
    simp only [lp_signed]
    exact (hc i).moment hq hC (fun j => (v j) i)) hl hr
  have ha := Real.rpow_le_rpow (by positivity) hm (by positivity : 0 ≤ 1/q)
  rw [Real.mul_rpow (by positivity) (expect_nonneg fun _ _ => by positivity),
    ← Real.rpow_mul hC, mul_one_div_cancel hq.ne', Real.rpow_one,
    expect_eq_sum_div_card, card_univ] at ha
  simp only [Cube, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat] at ha
  exact ha

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem sub_cotype (hc : HasCotype X q C) (V : Submodule ℝ X) : HasCotype V q C := by
  intro n v
  have hh := hc n (fun i => (v i : X))
  have he (ε : Cube n) :
      rademacherSum (fun i => (v i : X)) ε = (rademacherSum v ε : V) := by
    symm
    change V.subtype (∑ i, if ε i then v i else -v i) = _
    rw [map_sum, rademacherSum]
    apply sum_congr rfl
    intro i _
    split <;> rfl
  unfold cubeLp at hh
  simp_rw [he] at hh
  exact hh

theorem separable_span [CompleteSpace X] {S : Type} [Countable S] (f : S → X)
    (hc : HasCotype X q C) :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y)
      (_ : CompleteSpace Y) (_ : TopologicalSpace.SeparableSpace Y),
      HasCotype Y q C ∧ ∃ g : S → Y, ∀ x y, ‖g x - g y‖ = ‖f x - f y‖ := by
  let V := Submodule.span ℝ (Set.range f)
  let Y := V.topologicalClosure
  have hcl : IsClosed (Y : Set X) := V.isClosed_topologicalClosure
  have hsp : TopologicalSpace.IsSeparable (Y : Set X) :=
    (Set.countable_range f).isSeparable.span.closure
  have hmem (x : S) : f x ∈ Y :=
    V.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self x))
  exact ⟨Y, inferInstance, inferInstance, hcl.completeSpace_coe, hsp.separableSpace,
    sub_cotype hc Y, fun x => ⟨f x,hmem x⟩, fun _ _ => rfl⟩

end SharpMetricCotype.Lower
