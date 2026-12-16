import SharpMetricCotype.Price.Distances

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Endpoint
namespace Bits

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [Nonempty S]
    {r : ℝ}

def spread (x : S → I → UnitBit) (m : S → ℝ) :=
  Real.sqrt (∑ y, ∑ z, m y * m z * distSq univ (x z) (x y))

omit [Fintype I] [DecidableEq I] in
lemma distSq_nn (s : Finset I) (x y : I → UnitBit) : 0 ≤ distSq s x y :=
  sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq I] in
lemma centre (x : S → I → UnitBit) (m : S → ℝ) (hm : ∀ u, 0 ≤ m u) :
    ∃ c, ∑ z, m z * Real.sqrt (distSq univ (x z) c) ≤ spread x m := by
  let F (y : S) := ∑ z, m z * distSq univ (x z) (x y)
  obtain ⟨y,_,hy⟩ := exists_min_image univ F univ_nonempty
  refine ⟨x y, le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)⟩
  have hd (i j : S) := distSq_nn univ (x i) (x j)
  rw [spread,Real.sq_sqrt (sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hm i) (hm j)) (hd j i))]
  let a (z : S) := Real.sqrt (m z)
  let b (z : S) := a z * Real.sqrt (distSq univ (x z) (x y))
  have hab (z : S) : a z*b z = m z * Real.sqrt (distSq univ (x z) (x y)) := by
    unfold b a
    rw [← mul_assoc,← sq,Real.sq_sqrt (hm z)]
  have hs := Finset.sum_mul_sq_le_sq_mul_sq univ a b
  simp_rw [hab] at hs
  simp only [b,a,mul_pow,Real.sq_sqrt (hm _),Real.sq_sqrt (hd _ _)] at hs
  refine hs.trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  exact (mul_le_mul_of_nonneg_left (hy i (mem_univ _)) (hm i)).trans_eq
    (by simp only [F,mul_sum,mul_assoc])

def mass (hr : 1 ≤ r) (x : S → I → UnitBit) (v : S → ℝ)
    (z : I → Bool) (u : S) := observation hr (x u) z * v u

omit [Nonempty S] in
theorem spread_size (hr : 1 ≤ r) (x : S → I → UnitBit) (v : S → ℝ)
    (hv : ∀ u, 0 ≤ v u) :
    size (fun z => spread x (mass hr x v z)) ≤ 2*r * ∑ u, v u := by
  have nn (z : I → Bool) (u : S) : 0 ≤ mass hr x v z u :=
    mul_nonneg ((bitObs.tensor I).pos _ _) (hv u)
  apply size_le (mul_nonneg (by positivity) (sum_nonneg fun u _ => hv u))
  have ha (z : I → Bool) :
      spread x (mass hr x v z)^2 =
      ∑ u, ∑ w, mass hr x v z u * mass hr x v z w * distSq univ (x w) (x u) :=
    Real.sq_sqrt (sum_nonneg fun u _ => sum_nonneg fun w _ =>
      mul_nonneg (mul_nonneg (nn z u) (nn z w)) (distSq_nn _ _ _))
  simp_rw [ha]
  rw [sum_comm,mul_pow,sq (∑ u, v u),sum_mul,mul_sum]
  apply sum_le_sum
  intro u _
  rw [sum_comm,mul_sum,mul_sum]
  apply sum_le_sum
  intro w _
  have h := mul_le_mul_of_nonneg_left (overlap hr (x w) (x u)) (mul_nonneg (hv u) (hv w))
  simp only [mul_sum] at h
  exact le_trans (le_of_eq (sum_congr rfl fun _ _ => by unfold mass; ring)) (h.trans_eq (by ring))

end Bits

end SharpMetricCotype.Price
