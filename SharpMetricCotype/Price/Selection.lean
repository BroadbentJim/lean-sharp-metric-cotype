import SharpMetricCotype.Price.Distances

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Endpoint
namespace Bits

variable {I : Type} [Fintype I] [DecidableEq I] {k s t : ℕ}

def loadAt (a : Fin k → ℝ) (T : Fin k → Finset I) (j : I) :=
  ∑ i, if j ∈ T i then a i ^ 2 else 0

lemma choose_common (a : Fin k → ℝ) (ha : ∑ i, a i ^ 2 = 1)
    (T : Fin k → Finset I) (hT : ∀ i, (T i).card ≤ s) (ht : 0 < t) :
    ∃ S : Finset I, S.card ≤ t ∧ ∀ j, j ∉ S → loadAt a T j ≤ (s:ℝ)/t := by
  let S := univ.filter fun j => (s:ℝ)/t < loadAt a T j
  refine ⟨S,?_,fun j hj => le_of_not_gt (fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩))⟩
  have hfull : ∑ j, loadAt a T j ≤ s := by
    unfold loadAt
    rw [sum_comm]
    calc
      _ ≤ ∑ i, (s:ℝ) * a i ^ 2 := by
        apply sum_le_sum
        intro i _
        rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT i) (sq_nonneg _)
      _ = _ := by rw [← mul_sum,ha,mul_one]
  by_contra hn
  have hcard := lt_of_not_ge hn
  have hne : S.Nonempty := card_pos.mp (by omega)
  have hlt : ∑ _j ∈ S, (s:ℝ)/t < ∑ j ∈ S, loadAt a T j :=
    sum_lt_sum_of_nonempty hne fun j hj => (mem_filter.mp hj).2
  have hle := sum_le_sum_of_subset_of_nonneg (f:=loadAt a T) (subset_univ S)
    (fun i _ _ => by unfold loadAt; exact sum_nonneg fun j _ => by split <;> positivity)
  rw [sum_const,nsmul_eq_mul] at hlt
  have hh := hlt.trans_le (hle.trans hfull)
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)] at hh
  have h' : (t:ℝ) < S.card := by exact_mod_cast hcard
  nlinarith [Nat.cast_nonneg (α:=ℝ) s]

lemma freeze_cost (a : Fin k → ℝ) (T : Fin k → Finset I)
    (S : Finset I) {l : ℝ} (hl : 0 ≤ l) (hS : ∀ j, j ∉ S → loadAt a T j ≤ l)
    (x c : I → UnitBit) :
    ∑ i, (a i * tv (read (T i) x - read (T i) (mask S x c)))^2 ≤
      16*l*distSq univ x c := by
  calc
    _ ≤ ∑ i, (a i)^2 * (16 * distSq (T i) x (mask S x c)) := by
      apply sum_le_sum
      intro i _
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine (pow_le_pow_left₀ (tv_nn _) (read_dist _ _ _) 2).trans_eq ?_
      rw [mul_pow,Real.sq_sqrt (show 0 ≤ distSq (T i) x (mask S x c)
        from sum_nonneg fun _ _ => sq_nonneg _)]
      norm_num
    _ ≤ _ := by
      have he (i : Fin k) : distSq (T i) x (mask S x c) =
          ∑ j, if j ∈ T i then ((x j).val - (mask S x c j).val)^2 else 0 := by
        rw [← sum_filter,filter_mem_eq_inter,univ_inter]; rfl
      simp_rw [he,mul_sum]
      rw [sum_comm]
      unfold distSq
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      by_cases hj : j ∈ S
      · simp [mask,hj]
        positivity
      have h := mul_le_mul_of_nonneg_right (hS j hj)
        (by positivity : 0 ≤ 16*((x j).val - (c j).val)^2)
      unfold loadAt at h
      rw [sum_mul] at h
      refine le_trans ?_ (h.trans_eq (by ring))
      apply sum_le_sum
      intro i _
      by_cases hi : j ∈ T i <;> simp [hi,mask,hj]

end Bits

end SharpMetricCotype.Price
