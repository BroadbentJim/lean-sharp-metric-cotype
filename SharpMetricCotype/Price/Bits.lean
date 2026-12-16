import SharpMetricCotype.Endpoint.TensorLaw

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Endpoint
/-- Nonnegative unit vectors on the quarter circle, with no trigonometry. -/
def bit (x : ℝ) (i : Bool) : ℝ :=
  if i then 2*x/(1+x^2) else (1-x^2)/(1+x^2)

def bitObs : Observation (Set.Icc (0:ℝ) 1) Bool where
  root x := bit x.val
  pos x i := by
    obtain ⟨hx,hx'⟩ := x.property
    cases i
    · exact div_nonneg (by nlinarith : 0 ≤ 1-x.val^2) (by positivity)
    · exact div_nonneg (by positivity : 0 ≤ 2*x.val) (by positivity)
  unit x := by
    simp only [Fintype.sum_bool,bit,ite_true,Bool.false_eq_true,ite_false]
    field_simp
    ring

lemma bit_distance (x y : ℝ) :
    (∑ i : Bool, (bit x i - bit y i)^2) =
      4*(x-y)^2 / ((1+x^2)*(1+y^2)) := by
  simp only [Fintype.sum_bool,bit,ite_true,Bool.false_eq_true,ite_false]
  field_simp
  ring

/-- The squared distance times affinity is bounded by a dimension-free
    constant as soon as it is controlled one coordinate at a time. -/
lemma product_overlap {ι : Type} (s : Finset ι) (a d : ι → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1)
    (hd : ∀ i, d i ≤ B * (1-a i)) :
    (∑ i ∈ s, d i) * (∏ i ∈ s, a i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | @insert i s hi ih =>
    have hp : 0 ≤ ∏ j ∈ s, a j := prod_nonneg fun j _ => (ha j).1
    have hq : ∏ j ∈ s, a j ≤ 1 :=
      prod_le_one₀ (fun j _ => (ha j).1) fun j _ => (ha j).2
    have he : d i * (a i * ∏ j ∈ s, a j) ≤ B * (1-a i) :=
      (mul_le_mul_of_nonneg_right (hd i) (mul_nonneg (ha i).1 hp)).trans
        (mul_le_of_le_one_right (mul_nonneg hB (sub_nonneg.mpr (ha i).2))
          ((mul_le_of_le_one_left hp (ha i).2).trans hq))
    rw [sum_insert hi,prod_insert hi]
    linarith only [he, mul_le_mul_of_nonneg_left ih (ha i).1]

end SharpMetricCotype.Price
