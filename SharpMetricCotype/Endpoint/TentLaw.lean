import SharpMetricCotype.Endpoint.Tent
import SharpMetricCotype.Endpoint.TensorLaw
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

namespace Tent
variable {k : ℕ} {x y : ℤ} {F : Finset ℤ}

lemma diff (hk : 0 < k) (hx : sites k x ⊆ F) (hy : sites k y ⊆ F) :
    ∑ z ∈ F, (amp k (z-x)-amp k (z-y))^2 ≤ 10*k*((x:ℝ)-y)^2 := by
  let P := sites k x ∪ sites k y
  have hp : P ⊆ F := union_subset hx hy
  have hc : (P.card:ℝ) ≤ 10*k := by
    exact_mod_cast (show P.card ≤ 10*k from (card_union_le _ _).trans (by rw [card,card];omega))
  rw [← sum_subset hp (show ∀ z ∈ F, z ∉ P → (amp k (z-x)-amp k (z-y))^2 = 0 from by
    intro z _ hz
    simp only [P,mem_union,not_or] at hz
    rw [outside hz.1,outside hz.2];ring)]
  calc
    _ ≤ ∑ _z ∈ P, ((x:ℝ)-y)^2 := by
      refine sum_le_sum fun z _ => ?_
      have h := lip k (z-x) (z-y)
      rw [Int.cast_sub,Int.cast_sub,sub_sub_sub_cancel_left,abs_sub_comm (y:ℝ)] at h
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

variable {A : Type} {p : A → ℤ} (hk : 0 < k) (hF : ∀ a, sites k (p a) ⊆ F)

def law (hk : 0 < k) (hF : ∀ a, sites k (p a) ⊆ F) : Observation A F where
  root a w := amp k (w.val-p a) / Real.sqrt (energy k)
  pos a w := div_nonneg (amp_nn _ _) (Real.sqrt_nonneg _)
  unit a := by
    simp only [div_pow,Real.sq_sqrt (energy_pos hk).le,← sum_div]
    rw [Finset.sum_coe_sort F (fun z => amp k (z-p a)^2),mass (hF a),div_self (energy_pos hk).ne']

include hk hF

lemma centered (a : A) :
    ∑ z : F, ((z.val:ℝ)-p a) * (law hk hF).root a z^2 = 0 := by
  simp only [law,div_pow,← mul_div_assoc,← sum_div]
  rw [Finset.sum_coe_sort F (fun z => ((z:ℝ)-p a) * amp k (z-p a)^2),mean (hF a),zero_div]

lemma moment (a : A) :
    ∑ z : F, ((z.val:ℝ)-p a)^2 * (law hk hF).root a z^2 ≤ (2*(k:ℝ))^2 := by
  refine le_trans ?_ (le_of_eq (show (2*(k:ℝ))^2 * (∑ z : F, (law hk hF).root a z^2) = _
    from by rw [(law hk hF).unit,mul_one]))
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  by_cases hz : z.val ∈ sites k (p a)
  · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hh : |(z.val:ℝ)-p a| ≤ 2*k := by
      exact_mod_cast (show |z.val-p a| ≤ 2*(k:ℤ) from by
        simp only [sites,mem_Icc] at hz;rw [abs_le];omega)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  simp [law,outside hz]

lemma distance (a b : A) :
    size ((law hk hF).root a - (law hk hF).root b)^2 ≤
      10/(k:ℝ)^2 * ((p a:ℝ)-p b)^2 := by
  simp only [size_sq,Pi.sub_apply,law,← sub_div,div_pow,Real.sq_sqrt (energy_pos hk).le,← sum_div]
  rw [Finset.sum_coe_sort F (fun z => (amp k (z-p a) - amp k (z-p b))^2),
    div_le_iff₀ (energy_pos hk)]
  refine (diff hk (hF a) (hF b)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (lower k) (by positivity))
  apply le_of_eq
  field_simp

end Tent

end SharpMetricCotype.Endpoint
