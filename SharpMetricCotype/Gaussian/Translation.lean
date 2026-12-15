import SharpMetricCotype.Gaussian.Height
import SharpMetricCotype.Gaussian.Hellinger
noncomputable section
open Finset Real MeasureTheory ProbabilityTheory
open scoped BigOperators Topology
namespace SharpMetricCotype.Gaussian
open Endpoint
variable {I : Type} [Fintype I] {J : Type} [Fintype J] {X : Type} [MeasurableSpace X]

variable [DecidableEq J]

lemma tilt_vector (R : J → ℝ) (hr : ∀ j, 0 < R j) (M : Finset J) (v : I → ℝ) :
    Tilt (law I R) (shift M v)
      (fun y => ∑ j, ∑ i, ratio (R j) (if j ∈ M then v i else 0) (y j i)) := by
  have he : shift M v = fun y j i => y j i + (if j ∈ M then v i else 0) := by
    ext y j i;by_cases h : j ∈ M <;> simp [shift,h]
  rw [he]
  apply Tilt.product (fun j => block I (R j))
    (fun j (z : I → ℝ) i => z i + (if j ∈ M then v i else 0))
    (fun j z => ∑ i, ratio (R j) (if j ∈ M then v i else 0) (z i))
  intro j
  exact Tilt.product (fun _ : I => normal (R j))
    (fun i z => z + (if j ∈ M then v i else 0))
    (fun i => ratio (R j) (if j ∈ M then v i else 0))
    (fun i => tilt_real (hr j) _)

lemma translate (r : J → ℝ) (hr : ∀ j, 0 < r j) (M : Finset J) (v : I → ℝ)
    (hv : size v ≤ 2) (p : (J → I → ℝ) → ℝ) (hm : Measurable p) (hp : ∀ x, |p x| ≤ 1) :
    let μ := law I (fun j => 2*r j)
    |(∫ y, p (shift M v y) ∂μ) - ∫ y, p y ∂μ| ≤ ∑ j ∈ M, 1/r j := by
  intro μ
  rcases M.eq_empty_or_nonempty with he|he
  · rw [he]
    have e : shift (∅ : Finset J) v = id := by ext;simp [shift]
    simp [e]
  let R := fun j => 2*r j
  have hr' (j : J) : 0 < R j := mul_pos (by norm_num) (hr j)
  let d := ∑ j ∈ M, 1/r j
  have hd : 0 < d := sum_pos (fun j _ => one_div_pos.mpr (hr j)) he
  let E := ∑ j, ∑ i, (if j ∈ M then v i else 0)^2/(8*(R j)^2)
  refine compare (tilt_vector R hr' M v) (tilt_vector R hr' M (fun i => v i/2))
    hd (E := E) ?_ ?_ p hm hp
  · have e : E = ∑ j ∈ M, size v^2/(8*(R j)^2) := by
      unfold E
      rw [← sum_add_sum_compl M]
      have hn : ∑ j ∈ Mᶜ, ∑ i, (if j ∈ M then v i else 0)^2/(8*(R j)^2) = 0 :=
        sum_eq_zero fun j hj => by simp [mem_compl.mp hj]
      rw [hn,add_zero]
      exact sum_congr rfl fun j hj => by simp [hj,size_sq,sum_div]
    rw [e]
    calc
      _ ≤ ∑ j ∈ M, (1/r j)*d/8 := by
        refine sum_le_sum fun j hj => ?_
        have h : 1/r j ≤ d := single_le_sum (f := fun i => 1/r i)
          (fun i _ => (one_div_pos.mpr (hr i)).le) hj
        have hp := hr j
        refine le_trans ?_ (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left h (by positivity)) (by norm_num : (0:ℝ) ≤ 8))
        unfold R
        field_simp
        nlinarith [size_nn v]
      _ = _ := by rw [← sum_div,← sum_mul,sq]
  intro y
  unfold E
  rw [sum_div,← sum_neg_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_div,← sum_neg_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold ratio;split <;> ring

end SharpMetricCotype.Gaussian
