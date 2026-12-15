import SharpMetricCotype.Gaussian.Height
noncomputable section
open Finset Real MeasureTheory
open scoped BigOperators Topology
namespace SharpMetricCotype.Gaussian
open Endpoint
variable {I : Type} [Fintype I] {J : Type} [Fintype J] {τ L r s t δ η n : ℝ}


/-- The majorant controls the exceptional event without any independence
assumption on the list of centres. -/
def Except {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (c : ℝ) (P : Ω → Prop) :=
  ∃ e : Ω → ℝ, Integrable e μ ∧ (∀ y, 0 ≤ e y) ∧
    (∫ y, e y ∂μ) ≤ c ∧ ∀ y, e y < 1 → P y

lemma collect {Ω U : Type} [MeasurableSpace Ω] {μ : Measure Ω} {c : ℝ}
    {P : U → Ω → Prop} (C : Finset U) (h : ∀ u, Except μ c (P u)) :
    Except μ (C.card*c) (fun y => ∀ u ∈ C, P u y) := by
  unfold Except at h
  choose e hi hn hb hp using h
  refine ⟨fun y => ∑ u ∈ C, e u y,integrable_finsetSum _ (fun u _ => hi u),
    fun y => sum_nonneg (fun u _ => hn u y),?_,?_⟩
  · rw [integral_finsetSum _ (fun u _ => hi u)]
    exact (sum_le_sum (fun u _ => hb u)).trans_eq (by rw [sum_const,nsmul_eq_mul])
  intro y hy u hu
  exact hp u y ((single_le_sum (f := fun i => e i y) (fun i _ => hn i y) hu).trans_lt hy)

variable {S : J → ℕ} {T R : J → ℝ} [DecidableEq J]
variable (p : ∀ j, Score I (S j) L (T j))
def cost (L η δ : ℝ) (T : J → ℝ) (M : Finset J) (j : J) :=
  overhead L η δ + if j ∈ M then 0 else 8*δ/T j

def elem (η δ : ℝ) (M : Finset J) (w v : I → ℝ) (j : J) (y : J → I → ℝ) :=
  let g := dot ((p j).G w) (shift M v y j)
  let g' := dot ((p j).G (w+v)) (y j)
  let d := L/90*(a L η+b L η δ)+2*a L η
  |g| ≤ d ∧ |g'| ≤ d ∧
    |(p j).H w + g - ((p j).H (w+v) + g')| ≤ cost L η δ T M j

namespace Setup
variable (h : Setup I J n L η δ S T R)
include h
lemma block_estimate (M : Finset J) (w v : I → ℝ) (hv : ‖v‖ ≤ δ) (hu : size v ≤ 2) (j : J) :
    Except (law I R) (4*exp (-(4*L))) (elem p η δ M w v j) := by
  obtain ⟨e,ei,en,ec,eh⟩ := penalty R j _ (h.rp j).le h.ap (h.base j (p j) w) h.large
  obtain ⟨f,fi,fn,fc,fh⟩ := penalty R j _ (h.rp j).le h.bp (h.swing j (p j) w v hv) h.large
  refine ⟨fun y => e y + f y,ei.add fi,fun y => add_nonneg (en y) (fn y),?_,?_⟩
  · rw [integral_add ei fi];linarith
  intro y hy
  have h1 := abs_le.mp (eh y (by linarith [fn y]))
  have h2 := fh y (by linarith [en y])
  rw [dot_sub,abs_le] at h2
  have h3 := abs_le.mp (h.drift j (p j) w v hu)
  have h4 := mul_pos (div_pos h.lp (by norm_num : (0:ℝ)<90)) h.bp
  simp only [elem,cost,shift,overhead,abs_le]
  split_ifs
  · rw [dot_add]
    have h5 := abs_le.mp (h.tangent j (p j) w v hv hu)
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [h1,h2,h3,h4,h5,h.ap]
  have h5 := abs_le.mp (h.stationary j (p j) w v hv)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [h1,h2,h4,h5,h.ap,h.bp]
end Setup

end SharpMetricCotype.Gaussian
