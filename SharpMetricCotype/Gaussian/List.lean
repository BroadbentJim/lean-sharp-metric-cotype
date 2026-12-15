import SharpMetricCotype.Gaussian.Budget
noncomputable section
open Finset Real MeasureTheory
open scoped BigOperators Topology
namespace SharpMetricCotype.Gaussian
open Endpoint
variable {I : Type} [Fintype I] {J : Type} [Fintype J] {τ L r s t δ η n : ℝ}


variable {S : J → ℕ} {T R : J → ℝ} [DecidableEq J]
namespace Setup
variable (h : Setup I J n L η δ S T R)
include h

variable (p : ∀ j, Score I (S j) L (T j))

lemma at_point (M : Finset J) (w v : I → ℝ) (hv : ‖v‖ ≤ δ) (hu : size v ≤ 2) {u : ℝ}
    (hc : u ≤ 2) :
    Except (law I R) ((Fintype.card J:ℝ)*(4*exp (-(4*L))))
      (fun y => |height p u w (shift M v y)-height p u (w+v) y| ≤ ∑ j, cost L η δ T M j) := by
  have h' := collect univ (h.block_estimate p M w v hv hu)
  rw [card_univ] at h'
  obtain ⟨e,hi,hn,hb,he⟩ := h'
  refine ⟨e,hi,hn,hb,?_⟩
  intro y hy
  have H := he y hy
  have h1 : |Z p w (shift M v y)| ≤ 1 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i hi => (H i hi).1)).trans ?_)
    rw [sum_const,card_univ,nsmul_eq_mul];exact h.narrow
  have h2 : |Z p (w+v) y| ≤ 1 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i hi => (H i hi).2.1)).trans ?_)
    rw [sum_const,card_univ,nsmul_eq_mul];exact h.narrow
  rw [uncut p hc h1,uncut p hc h2]
  refine (clip_le _ _).trans ?_
  rw [abs_sub_comm,show (u-F p (w+v)-Z p (w+v) y)-(u-F p w-Z p w (shift M v y)) =
    (F p w+Z p w (shift M v y))-(F p (w+v)+Z p (w+v) y) by ring]
  unfold F Z
  rw [← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i hi => (H i hi).2.2))

lemma estimate {X : Type} (M : Finset J) (w : X → I → ℝ) (v : I → ℝ) (hv : ‖v‖ ≤ δ) (hu : size v ≤ 2) {u : ℝ}
    (hc : u ≤ 2) (C : Finset X) (hn : C.Nonempty) (hn' : (C.card:ℝ) ≤ n^2) :
    L^2*(∫ y, ⨆ c : C, |height p u (w c.val) (shift M v y) -
      height p u (w c.val+v) y| ∂law I R) ≤ 12*(δ*(η+∑ j ∈ Mᶜ, D L (T j))) := by
  let _ : Nonempty C := hn.to_subtype
  let f := fun (y : J → I → ℝ) (c : X) =>
    |height p u (w c) (shift M v y) - height p u (w c+v) y|
  let d := ∑ j, cost L η δ T M j
  have hd : 0 ≤ d := by
    have hl := h.lp
    have he := h.bp
    have ht := h.step.1
    refine sum_nonneg fun i _ => ?_
    have hi := (h.radius i).1
    unfold cost overhead
    split <;> positivity
  have hm (c : X) : Measurable (fun y => f y c) :=
    (((measurable_height p u).comp ((measurable_const (a := w c)).prodMk (shift_cont M v).measurable)).sub
      ((measurable_height p u).comp ((measurable_const (a := w c+v)).prodMk measurable_id))).norm
  have hc' (c : X) : Except (law I R) ((Fintype.card J:ℝ)*(4*exp (-(4*L))))
      (fun y => f y c ≤ d) := by
    unfold f
    exact h.at_point p M _ v hv hu hc
  obtain ⟨e,hi,he,hb,hh⟩ := collect (P := fun c y => f y c ≤ d) C hc'
  have hr (y : J → I → ℝ) (c : X) : f y c ≤ 1 := by
    have h1 := height_range p u (w c) (shift M v y)
    have h2 := height_range p u (w c+v) y
    exact abs_le.mpr ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩
  have ha (y : J → I → ℝ) : (⨆ c : C, f y c.val) ≤ d + e y := by
    refine ciSup_le fun c => ?_
    rcases lt_or_ge (e y) 1 with ht|ht
    · exact (hh y ht c.val c.property).trans (le_add_of_nonneg_right (he y))
    exact (hr y _).trans (ht.trans (le_add_of_nonneg_left hd))
  refine le_trans ?_ (h.budget M)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg L)
  have hi' : Integrable (fun y => ⨆ c : C, f y c.val) (law I R) := by
    refine Ranks.bounded _ (Measurable.iSup fun c : C => hm c.val) (a := 1) fun y => ?_
    obtain ⟨c,hc⟩ := hn
    rw [abs_of_nonneg ((abs_nonneg _).trans (le_ciSup (f := fun z : C => f y z.val)
      (Set.finite_range _).bddAbove ⟨c,hc⟩))]
    exact ciSup_le fun _ => hr y _
  refine (integral_mono hi' ((integrable_const d).add hi) ha).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const d) hi,integral_const,probReal_univ,one_smul]
  exact add_le_add le_rfl (hb.trans (mul_le_mul_of_nonneg_right hn' (by positivity)))
end Setup

end SharpMetricCotype.Gaussian
