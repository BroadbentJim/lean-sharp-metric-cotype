import SharpMetricCotype.Price.Reflexive
import SharpMetricCotype.Price.TwoPrice

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Endpoint NormedSpace
open scoped ENNReal

theorem assemble_finite {q C : ℝ} {I : Type} [Countable I]
    (hq : 2 ≤ q) (hC : 0 ≤ C) (n b : I → ℕ) [∀ i, NeZero (b i)] (D : I → ℝ)
    (hn : ∀ i, 0 < n i) (hD : ∀ i, 0 ≤ D i)
    (pieces : ∀ i, Nonempty (FinitePiece (n i) (4*b i) q C (edgeCost q (D i) (n i) (b i)))) :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
      (_ : TopologicalSpace.SeparableSpace Y),
      Function.Surjective (inclusionInDoubleDual ℝ Y) ∧ First Y q C ∧
      ∀ i, (∃ f : Torus (n i) (4*b i) → Y, Lengths f (edgeCost q (D i) (n i) (b i))) ∧
        ∀ (M : ℕ) [NeZero M], 2 ∣ M → ∃ g : Torus (n i) M → Y, rejects q (D i) (b i) g := by
  classical
  let W := fun i => Classical.choice (pieces i)
  let E := fun i => (W i).X
  let p := ENNReal.ofReal q
  have hq' : 0 < q := by linarith
  have hp : 1 ≤ p := by simpa [p] using ENNReal.ofReal_le_ofReal (show 1 ≤ q by linarith)
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  have he : p.toReal = q := ENNReal.toReal_ofReal hq'.le
  have hc : First (lp E p) q C := first_lp hq' he hC (fun i => (W i).cot)
  refine ⟨lp E p,inferInstance,inferInstance,inferInstance,SumSpace.separable (he.symm ▸ hq'),
    SumSpace.reflexive (he.symm ▸ hq),hc,?_⟩
  intro i
  let f := fun x => lp.single (E:=E) p i ((W i).f x)
  have dist (x y) : ‖f x - f y‖ = ‖(W i).f x - (W i).f y‖ := by
    unfold f
    rw [← lp.single_sub,lp.norm_single (zero_lt_one.trans_le hp)]
  have hf : Lengths f (edgeCost q (D i) (n i) (b i)) :=
    ⟨fun x j => by rw [dist]; exact (W i).lengths.far x j,
     fun x u => by rw [dist]; exact (W i).lengths.near x u⟩
  exact ⟨⟨f,hf⟩,fun M _ h => obstruction hq (hn i) (hD i) hf h⟩

/-- One space for all admissible triples, before fixing a side or a law. -/
theorem two_witness {C : ℝ} (hC : Real.sqrt 2 < C) :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
      (_ : TopologicalSpace.SeparableSpace Y),
      Function.Surjective (inclusionInDoubleDual ℝ Y) ∧ First Y 2 C ∧
      ∀ (n K b : ℕ), 0 < n → 0 < K → Real.sqrt n ≤ b → Two.fit n b K (Real.sqrt 2/C) →
        ∀ (M : ℕ) [NeZero M], 2 ∣ M →
          ∃ g : Torus n M → Y, rejects 2 (11*(Real.sqrt 2/C)^K) b g := by
  have hc : 0 < C := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).trans hC
  let I := {i : ℕ × ℕ × ℕ // 0 < i.1 ∧ 0 < i.2.1 ∧ Real.sqrt i.1 ≤ i.2.2 ∧
    Two.fit i.1 i.2.2 i.2.1 (Real.sqrt 2/C)}
  let b := fun i : I => i.val.2.2
  let _ : ∀ i, NeZero (b i) := fun i => by
    have h := i.property.1
    have hh := lt_of_lt_of_le (by positivity : 0 < Real.sqrt i.val.1) i.property.2.2.1
    exact ⟨(Nat.cast_pos.mp hh).ne'⟩
  obtain ⟨Y,g,l,a,s,hr,ht,hw⟩ := assemble_finite le_rfl hc.le (fun i : I => i.val.1)
    b (fun i => 11*(Real.sqrt 2/C)^i.val.2.1)
    (fun i => i.property.1) (fun i => by positivity) (fun i =>
      two_piece hC i.property.2.1 i.property.1 i.property.2.2.1 i.property.2.2.2)
  exact ⟨Y,g,l,a,s,hr,ht,fun n K b hn hk hb hf => (hw ⟨(n,K,b),hn,hk,hb,hf⟩).2⟩

end SharpMetricCotype.Price
