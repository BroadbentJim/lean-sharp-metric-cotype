import SharpMetricCotype.Price.TwoCotype
import SharpMetricCotype.Endpoint.Square

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Endpoint Bits
namespace Two
open Square
variable {n b : ℕ} [NeZero b]

def walk (x : Torus n (4*b)) (i : Idx n) : UnitBit :=
  ⟨((code x i).val:ℝ)/b,by
    have hi := mem_Icc.mp (code x i).property
    have hb : 0 < (b:ℝ) := by exact_mod_cast NeZero.pos b
    exact ⟨div_nonneg (by exact_mod_cast hi.1) hb.le,
      (div_le_one hb).mpr (by exact_mod_cast hi.2)⟩⟩

theorem far_walk (x : Torus n (4*b)) (j : Fin n) :
    ∃ i, |(walk (x+axis (4*b) j) i).val - (walk x i).val| = 1 := by
  obtain ⟨w,hw⟩ := opp (x j)
  refine ⟨(j,w),?_⟩
  have hb : 0 < (b:ℝ) := by exact_mod_cast NeZero.pos b
  rw [abs_sub_comm]
  simp only [walk,Square.code,Pi.add_apply,axis,Pi.single_eq_same,← sub_div,abs_div,abs_of_pos hb]
  rw [div_eq_iff hb.ne',one_mul]
  exact_mod_cast hw

variable (x : Torus n (4*b)) (u : Fin n → Option Bool)

theorem near_walk (T : Finset (Idx n)) :
    Real.sqrt (distSq T (walk (x+ternary (4*b) u)) (walk x)) ≤
      Real.sqrt T.card / b := by
  have hb : 0 < (b:ℝ) := by exact_mod_cast NeZero.pos b
  rw [Real.sqrt_le_iff,div_pow,Real.sq_sqrt (by positivity)]
  refine ⟨by positivity,?_⟩
  unfold distSq
  calc
    _ ≤ ∑ _i ∈ T, (1:ℝ)/b^2 := by
      apply sum_le_sum
      intro i _
      simp only [walk,Square.code,Pi.add_apply,ternary,← sub_div,div_pow]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h := local_step (x i.1) i.2 (u i.1)
      have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs,one_pow] at hh
      exact_mod_cast hh
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one_div]

theorem near_all :
    Real.sqrt (distSq univ (walk (x+ternary (4*b) u)) (walk x)) ≤
      Real.sqrt 2 * Real.sqrt n / b := by
  refine (near_walk x u univ).trans_eq ?_
  simp [Idx,mul_comm (n:ℝ) 2,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]

end Two

end SharpMetricCotype.Price
