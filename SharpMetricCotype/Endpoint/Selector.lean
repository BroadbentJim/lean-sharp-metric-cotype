import SharpMetricCotype.Endpoint.Packing
import SharpMetricCotype.Endpoint.Smooth

/-! Choose one centre per observation for the whole tuple. -/
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

namespace Observation
variable {S Ω Z : Type} [Fintype S] [Nonempty S] [Fintype Ω] (B : Observation S Ω)
variable {η : ℝ} {a : Ω → ℝ}

theorem select (hη : 0 < η) (ha : Envelope a)
    (bad : S → S → Prop) [DecidableRel bad] (score : Ω → S → ℝ)
    (competitor : ∀ x y z, (x = y ∨ η^2/2 < B.affinity x y) → bad x z →
       ∑ w, (if score w z ≤ score w y then B.root x w ^ 2 else 0) ≤ η^4/2) :
    ∃ c : Ω → S, ∀ x, ∑ w, (if bad x (c w) then B.root x w * a w else 0) ≤ η := by
  classical
  obtain ⟨P,hP,hcov⟩ := B.cover ha hη
  have hp : ∃ c : Ω → S, P.Nonempty → ∀ w, c w ∈ P ∧ ∀ y ∈ P, score w (c w) ≤ score w y := by
    by_cases h : P.Nonempty
    · exact ⟨fun w => (exists_min_image P (score w) h).choose,fun _ w =>
        (exists_min_image P (score w) h).choose_spec⟩
    exact ⟨fun _ => Classical.arbitrary S,fun g => (h g).elim⟩
  obtain ⟨c,hc⟩ := hp
  refine ⟨c,fun x => ?_⟩
  by_cases hx : η < ∑ w, B.root x w * a w
  · obtain ⟨y,hy,hxy⟩ := hcov x hx
    have H := hc ⟨_,hy⟩
    let v (w : Ω) := if bad x (c w) then B.root x w else 0
    let cost (z : S) (w : Ω) := if bad x z then
      (if score w z ≤ score w y then B.root x w ^ 2 else 0) else 0
    have hv : ∑ w, v w ^ 2 ≤ η^2 := by
      calc
        _ ≤ ∑ w, ∑ z ∈ P, cost z w := by
          refine sum_le_sum fun w _ => ?_
          refine le_trans ?_ (single_le_sum (f := fun z => cost z w)
            (fun z _ => by unfold cost; split_ifs <;> positivity) (H w).1)
          simp only [v,cost,ite_eq_left ((H w).2 y hy)]
          split <;> simp
        _ ≤ ∑ _z ∈ P, η^4/2 := by
          rw [sum_comm]
          apply sum_le_sum
          intro z _
          by_cases hz : bad x z
          · simpa only [cost,ite_eq_left hz] using competitor x y z hxy hz
          simp [cost,hz]; positivity
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          nlinarith only [mul_le_mul_of_nonneg_right hP (sq_nonneg η)]
    calc
      _ = ∑ w, v w * a w := by simp only [v,ite_mul,zero_mul]
      _ ≤ size v * size a := schwarz v a
      _ ≤ size v := mul_le_of_le_one_right (size_nn _) (size_le zero_le_one (by simpa using ha.small))
      _ ≤ η := size_le hη.le hv
  refine le_trans (sum_le_sum ?_) (le_of_not_gt hx)
  intro w _
  split
  · exact le_rfl
  exact mul_nonneg (B.pos _ _) (ha.nn _)

end Observation

end SharpMetricCotype.Endpoint
