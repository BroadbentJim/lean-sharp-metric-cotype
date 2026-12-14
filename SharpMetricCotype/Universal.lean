module

public import SharpMetricCotype.DirectSum
public import SharpMetricCotype.Cyclic

@[expose] public section
/-! A single separable Banach space realising all the snowflaked tori. -/
noncomputable section
namespace SharpMetricCotype.Lower
open Finset Enflo
open scoped BigOperators ENNReal

abbrev Index := ℕ × ℕ+
abbrev GridAt (i : Index) := Torus i.1 i.2.val

def component {q : ℝ} (hq : 2 < q) (i : Index) :
    Model (GridAt i) cyclic q :=
  finiteModel cyclic_nn cyclic_sep hq 0

theorem universal {q : ℝ} (hq : 2 < q) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : CompleteSpace X) (_ : TopologicalSpace.SeparableSpace X),
      HasCotype X q Real.pi ∧
      ∀ (n m : ℕ) [NeZero m], ∃ f : Torus n m → X,
        ∀ x y, 0 < cyclic x y → ‖f x - f y‖ = cyclic x y ^ (1-2/q) := by
  classical
  let E := fun i => (component hq i).X
  let p := ENNReal.ofReal q
  have hq' : 0 < q := by linarith
  have hp : 1 ≤ p := by
    simpa [p] using ENNReal.ofReal_le_ofReal (show 1 ≤ q by linarith)
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hc : HasCotype (lp E p) q Real.pi :=
    lp_cotype hq' (ENNReal.toReal_ofReal hq'.le) Real.pi_pos.le (fun i => (component hq i).cot)
  let k := scale (1-2/q)
  have hk : 0 < k := scale_pos hq
  let f : (Σ i : Index, GridAt i) → lp E p :=
    fun a => k⁻¹ • lp.single p a.1 ((component hq a.1).f a.2)
  obtain ⟨X,hg,hsp,hcpl,hsep,hcot,g,he⟩ := separable_span f hc
  refine ⟨X,hg,hsp,hcpl,hsep,hcot,?_⟩
  intro n m inst
  let i : Index := (n, ⟨m,NeZero.pos m⟩)
  refine ⟨fun x => g ⟨i,x⟩,?_⟩
  intro x y hxy
  rw [he]
  dsimp only [f]
  rw [← smul_sub, ← lp.single_sub, norm_smul, lp.norm_single (zero_lt_one.trans_le hp),
    (component hq i).dist x y _ hxy (detect x y), Real.norm_of_nonneg (by positivity)]
  change k⁻¹ * (_ * k) = _
  field_simp

theorem lower {q : ℝ} (hq : 2 < q) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : CompleteSpace X) (_ : TopologicalSpace.SeparableSpace X),
      HasCotype X q Real.pi ∧
      ∀ (n m : ℕ) [NeZero m], 0 < n → 2 ∣ m → ∀ Γ : ℝ, 0 < Γ →
        Bound X q Γ n m →
          (2:ℝ) ^ (1-q/2) * Γ ^ (-q/2) * Real.sqrt n ≤ m := by
  obtain ⟨X,hg,hsp,hcpl,hsep,hcot,hf⟩ := universal hq
  refine ⟨X,hg,hsp,hcpl,hsep,hcot,?_⟩
  intro n m inst hn hm Γ hΓ hb
  obtain ⟨f,h⟩ := hf n m
  apply of_map hq.le hΓ hb f
  · intro ε x
    have he := short_dist hn hm x ε
    rw [h _ _ (by rw [he]; norm_num), he, Real.one_rpow]
  intro j x
  have he := long_dist hm x j
  have hm' : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
  rw [h _ _ (by rw [he]; positivity), he]

end SharpMetricCotype.Lower
