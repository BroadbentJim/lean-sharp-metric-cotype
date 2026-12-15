import SharpMetricCotype.DirectSum
import SharpMetricCotype.Weight
import SharpMetricCotype.Endpoint.Rounding

/-! Preservation of the first moment, with the same constant, in a single separable space. -/
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

open scoped ENNReal
open Lower

def First (X : Type) [NormedAddCommGroup X] (q C : ℝ) :=
  ∀ (k : ℕ) (v : Fin k → X), familyLp q v ≤ C * 𝔼 σ, ‖rademacherSum v σ‖

variable {q C : ℝ} {ι : Type} {E : ι → Type}
  [∀ i, NormedAddCommGroup (E i)] {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem first_lp (hq : 0 < q) (hp : p.toReal = q) (hC : 0 ≤ C)
    (hc : ∀ i, First (E i) q C) : First (lp E p) q C := by
  intro n v
  let w := fun σ => lp.toNorm (rademacherSum v σ)
  let z := ∑ σ : Cube n, w σ
  let d := (Fintype.card (Cube n) : ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hz (i : ι) : z i = ∑ σ : Cube n, ‖rademacherSum (fun j => v j i) σ‖ := by
    unfold z w
    erw [lp.coeFn_sum, Finset.sum_apply]
    apply sum_congr rfl
    intro σ _
    change ‖(rademacherSum v σ) i‖ = _
    rw [lp_signed]
  have hs (x : lp E p) : HasSum (fun i => ‖x i‖ ^ q) (‖x‖ ^ q) := by
    rw [← hp]
    exact lp.hasSum_norm (hp.symm ▸ hq) x
  have hl : HasSum (fun i => ∑ j, ‖v j i‖ ^ q) (∑ j, ‖v j‖ ^ q) :=
    hasSum_sum (fun j _ => hs (v j))
  have hr : HasSum (fun i => ‖z i‖ ^ q) (‖z‖ ^ q) := by
    rw [← hp]
    exact lp.hasSum_norm (hp.symm ▸ hq) z
  have hi (i : ι) : ∑ j, ‖v j i‖ ^ q ≤ (C/d)^q * ‖z i‖ ^ q := by
    have h := hc i n (fun j => v j i)
    rw [familyLp, expect_eq_sum_div_card, card_univ, ← hz] at h
    have h' := Real.rpow_le_rpow (by positivity) h hq.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq.ne', Real.rpow_one] at h'
    have hn : 0 ≤ z i := by rw [hz]; positivity
    rw [← Real.mul_rpow (by positivity) (norm_nonneg _), Real.norm_eq_abs, abs_of_nonneg hn]
    convert h' using 2
    change C / d * z i = C * (z i / d)
    ring
  have H := hasSum_le hi hl (hr.mul_left ((C/d)^q))
  have h := Real.rpow_le_rpow (by positivity) H (by positivity : 0 ≤ 1/q)
  rw [← Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_mul (by positivity),
    mul_one_div_cancel hq.ne', Real.rpow_one] at h
  refine h.trans ?_
  rw [expect_eq_sum_div_card, card_univ]
  have hnorm : ‖z‖ ≤ ∑ σ : Cube n, ‖rademacherSum v σ‖ := by
    simpa only [w, lp.norm_toNorm] using norm_sum_le univ w
  refine (mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ C/d)).trans_eq ?_
  unfold d; ring

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem first_sub (hc : First X q C) (V : Submodule ℝ X) : First V q C := by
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
  simp_rw [he] at hh
  exact hh

theorem first_span [CompleteSpace X] {S : Type} [Countable S] (f : S → X)
    (hc : First X q C) :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y)
      (_ : CompleteSpace Y) (_ : TopologicalSpace.SeparableSpace Y),
      First Y q C ∧ ∃ g : S → Y, ∀ x y, ‖g x - g y‖ = ‖f x - f y‖ := by
  let V := Submodule.span ℝ (Set.range f)
  let Y := V.topologicalClosure
  have hcl : IsClosed (Y : Set X) := V.isClosed_topologicalClosure
  have hsp : TopologicalSpace.IsSeparable (Y : Set X) :=
    (Set.countable_range f).isSeparable.span.closure
  have hmem (x : S) : f x ∈ Y :=
    V.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self x))
  exact ⟨Y, inferInstance, inferInstance, hcl.completeSpace_coe, hsp.separableSpace,
    first_sub hc Y, fun x => ⟨f x,hmem x⟩, fun _ _ => rfl⟩


theorem First.cotype {X : Type} [NormedAddCommGroup X] (h : First X q C)
    (hq : 2 ≤ q) (hC : 0 ≤ C) : HasCotype X q C := by
  intro k v
  apply (h k v).trans
  refine mul_le_mul_of_nonneg_left ?_ hC
  simpa [cubeLp,Cube,expect_eq_sum_div_card,Fintype.card_fun] using
    jensen_ge_two hq (fun σ => ‖rademacherSum v σ‖) (fun _ => norm_nonneg _)

/-- A finite witness may use its own norm, dimension and underlying type. -/
structure Piece (n m : ℕ) (q C s : ℝ) where
  X : Type
  [grp : NormedAddCommGroup X]
  [lin : NormedSpace ℝ X]
  [complete : CompleteSpace X]
  cot : First X q C
  f : Torus n m → X
  lengths : Lengths f s

attribute [instance] Piece.grp Piece.lin Piece.complete

theorem assemble (hq : 2 ≤ q) (hC : 0 ≤ C) (N : ℕ) (m : ℕ → ℕ) (s : ℕ → ℝ)
    (hm : ∀ n, N ≤ n → 0 < m n)
    (pieces : ∀ n, N ≤ n → Nonempty (Piece n (m n) q C (s n))) :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y)
      (_ : CompleteSpace Y) (_ : TopologicalSpace.SeparableSpace Y),
      First Y q C ∧ HasCotype Y q C ∧
      ∀ n, N ≤ n → ∃ f : Torus n (m n) → Y, Lengths f (s n) := by
  classical
  let I := {n : ℕ // N ≤ n}
  let nz (i : I) : NeZero (m i.val) := ⟨(hm _ i.property).ne'⟩
  let W := fun i : I => Classical.choice (pieces i.val i.property)
  let F := fun i : I => (W i).X
  let p := ENNReal.ofReal q
  have hq' : 0 < q := by linarith
  have hp : 1 ≤ p := by
    simpa [p] using ENNReal.ofReal_le_ofReal (show 1 ≤ q by linarith)
  let : Fact (1 ≤ p) := ⟨hp⟩
  have hc : First (lp F p) q C :=
    first_lp hq' (ENNReal.toReal_ofReal hq'.le) hC (fun i => (W i).cot)
  let g : (Σ i : I, Torus i.val (m i.val)) → lp F p :=
    fun a => lp.single p a.1 ((W a.1).f a.2)
  obtain ⟨Y,hg,hsp,hcpl,hsep,hcot,u,he⟩ := first_span g hc
  refine ⟨Y,hg,hsp,hcpl,hsep,hcot,hcot.cotype hq hC,?_⟩
  intro n hn
  let i : I := ⟨n,hn⟩
  have dist (x y : Torus n (m n)) :
      ‖u ⟨i,x⟩ - u ⟨i,y⟩‖ = ‖(W i).f x - (W i).f y‖ := by
    rw [he]
    dsimp only [g]
    rw [← lp.single_sub, lp.norm_single (zero_lt_one.trans_le hp)]
  refine ⟨fun x => u ⟨i,x⟩, ?_, ?_⟩
  · intro x j; rw [dist]; exact (W i).lengths.far x j
  · intro x e; rw [dist]; exact (W i).lengths.near x e

end SharpMetricCotype.Endpoint
