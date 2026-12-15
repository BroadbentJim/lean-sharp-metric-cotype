import SharpMetricCotype.Endpoint.AtTwo
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def size (a : ι → ℝ) := Real.sqrt (∑ i, a i ^ 2)

lemma size_nn (a : ι → ℝ) : 0 ≤ size a := Real.sqrt_nonneg _

lemma size_sq (a : ι → ℝ) : size a ^ 2 = ∑ i, a i ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

lemma size_le {a : ι → ℝ} {r : ℝ} (hr : 0 ≤ r) (h : ∑ i, a i ^ 2 ≤ r^2) :
    size a ≤ r := (Real.sqrt_le_iff.mpr ⟨hr,h⟩)

lemma size_coord (a : ι → ℝ) (i : ι) : |a i| ≤ size a := by
  apply le_of_sq_le_sq _ (size_nn _)
  rw [sq_abs, size_sq]
  exact single_le_sum (f := fun j => a j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)

lemma schwarz (a b : ι → ℝ) : ∑ i, a i * b i ≤ size a * size b :=
  Real.sum_mul_le_sqrt_mul_sqrt univ a b

lemma schwarz_abs (a b : ι → ℝ) : |∑ i, a i * b i| ≤ size a * size b := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [size, sq_abs,abs_mul] using schwarz (fun i => |a i|) (fun i => |b i|)

lemma size_sum (a : κ → ι → ℝ) :
    size (fun i => ∑ w, a w i) ≤ ∑ w, size (a w) := by
  let b := fun i => ∑ w, a w i
  change size b ≤ _
  rcases (size_nn b).eq_or_lt with h|h
  · rw [← h]; exact sum_nonneg fun _ _ => size_nn _
  apply le_of_mul_le_mul_right _ h
  rw [← sq,size_sq,sum_mul]
  simp_rw [sq]
  conv_lhs =>
    enter [2,i,1]
    unfold b
  simp_rw [sum_mul]
  rw [sum_comm]
  exact sum_le_sum fun w _ => schwarz (a w) b

lemma size_scale_bound (a b : ι → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ i, |a i| ≤ c * |b i|) : size a ≤ c * size b := by
  apply size_le (mul_nonneg hc (size_nn _))
  rw [mul_pow,size_sq,mul_sum]
  exact sum_le_sum fun i _ => by simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (ha i) 2


end SharpMetricCotype.Endpoint
