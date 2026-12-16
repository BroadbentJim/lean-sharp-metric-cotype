import SharpMetricCotype.Price.Room

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Endpoint Lower MeasureTheory Real Projected
namespace Design
variable (P : Design)

lemma exact_scale : scale P.α = 1/P.α + 1/P.rho := by
  have ha := P.ap
  have hb := P.asmall
  have hi := cap_int ha hb zero_lt_one zero_lt_one
  rw [show capped 1 1 = fun u => min 1 u by ext; simp [capped]] at hi
  have hh := hi.mono_set (show Set.Ioc (0:ℝ) 1 ⊆ Set.Ioi 0 from fun _ h => h.1)
  have ht := hi.mono_set (Set.Ioi_subset_Ioi (show (0:ℝ) ≤ 1 by norm_num))
  rw [scale,mass,← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),
    setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hh ht,add_comm]
  congr 1
  · have he : (∫ u in Set.Ioi (1:ℝ), Lower.density P.α u * min 1 u) =
        ∫ u in Set.Ioi (1:ℝ), u^(-P.α-1) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      dsimp only
      rw [min_eq_left (le_of_lt (show 1 < u from hu)),mul_one];rfl
    rw [he,integral_Ioi_rpow_of_lt (show -P.α-1 < -1 by linarith) zero_lt_one,
      sub_add_cancel,neg_div_neg_eq,Real.one_rpow]
  have he : (∫ u in Set.Ioc (0:ℝ) 1, Lower.density P.α u * min 1 u) =
      ∫ u in Set.Ioc (0:ℝ) 1, u^(-P.α) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    dsimp only
    rw [Lower.density,min_eq_right hu.2,Real.rpow_sub hu.1, Real.rpow_one,div_mul_cancel₀ _ hu.1.ne']
  rw [he,← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (show -1 < -P.α by linarith)),Real.one_rpow,
    Real.zero_rpow (by linarith : -P.α+1 ≠ 0),sub_zero,rho]
  ring

lemma scale_p : 0 < scale P.α := by
  rw [P.exact_scale]
  have := P.ap
  have := P.a1
  positivity

lemma identity : P.α * scale P.α = 1/P.rho := by
  have hr : 0 < 1-P.α := P.a1
  have := P.ap
  rw [P.exact_scale,rho]
  field_simp
  ring

def unit (n b : ℕ) := (n:ℝ)^(P.rho/2)/b
def tiny (x : ℝ) (n b : ℕ) := x^(-P.margin) * P.unit n b
def w (x : ℝ) := x^(-(3*P.rho))

lemma final_cost {n b : ℕ} {A : ℝ} (hn : 0 < (n:ℝ)) (hb : 0 < (b:ℝ)) (ha : 0 < A) :
    lastCost A n (1/b) P.α = (2:ℝ)^(P.rho/2)*A*scale P.α*P.unit n b := by
  have h : (A*(1/b:ℝ))^(1-P.α)*(A*(1/b:ℝ))^P.α = A*(1/b:ℝ) := by
    rw [← Real.rpow_add (by positivity),sub_add_cancel,Real.rpow_one]
  rw [lastCost,show A*(√(2*(n:ℝ))*(1/b)) = √(2*(n:ℝ))*(A*(1/b)) by ring,
    Real.mul_rpow (by positivity) (by positivity),mul_assoc _ _ ((A*(1/b:ℝ))^P.α),h,
    Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity),Real.mul_rpow (by positivity) hn.le,
    show 1/2*(1-P.α) = P.rho/2 by unfold rho; ring,unit]
  ring
end Design

end SharpMetricCotype.Price
