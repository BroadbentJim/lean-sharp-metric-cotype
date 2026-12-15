import SharpMetricCotype.Endpoint.Box

/-! Localisation at two by a finite lattice observation, for arbitrary box data. -/
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

namespace Lattice
open Observation
variable {I S Z : Type} [Fintype I] [DecidableEq I] [Fintype S] [Nonempty S] [Fintype Z]
    {k l s : ℕ} {η τ M L R : ℝ}

theorem Box.lift (P : Box Z I) (p : S → Z)
    (hk : 0 < k) (hl : 0 < l) (hη : 0 < η)
    (hR : R*η^2 = 4*(2*k)) (hR' : 0 < R)
    (ht : 0 < τ) (hr : 16*R^2 ≤ s*τ^2)
    (hs : 80*(s:ℝ) ≤ (L/2)^2 * (l:ℝ)^2)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (he : M * (τ + 2*l) ≤ 2*η) :
    let B := kernel hk (fun x => P.z (p x))
    TwoLift (B.tests p P.d M) (B.tests p P.d L) η := by
  intro B
  apply smooth_lift
  intro a ha
  let X := fun x => realPoint (P.z (p x))
  let bad (x y : S) := 16*R^2 < disp (X x) (X y)
  let score := fun w x => disp (realPoint (visible k (fun x => P.z (p x)) w)) (X x)
  have hcov := kernel_cov hk (fun x => P.z (p x))
  let : DecidableRel bad := fun x y => inferInstanceAs (Decidable (16*R^2 < disp (X x) (X y)))
  obtain ⟨c,hc⟩ := B.select hη ha bad score (hcov.beat hη (by positivity) hR hR')
  let err (x : S) (w : Sample k (fun y => P.z (p y))) :=
    2*η + if bad x (c w) then (2:ℝ) else 0
  refine ⟨⟨fun w => (P.channel hl (p (c w)) s).smooth (P.output l s (p (c w))),
    err,?_,?_,?_,?_,?_⟩⟩
  · intro x w; unfold err;split <;> positivity
  · intro x
    calc
      _ = 2*η*(∑ w, B.root x w * a w) +
          2 * ∑ w, (if bad x (c w) then B.root x w * a w else 0) := by
        rw [mul_sum,mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by unfold err; split <;> ring
      _ ≤ _ := by nlinarith [B.overlap ha x,hc x]
  · intro w g C hg z
    exact bound _ _ hg z
  · intro w g C hg y z
    have hC := (abs_nonneg _).trans (hg y)
    exact (smooth_lip _ _ hg y z).trans ((mul_le_mul_of_nonneg_right
      (P.price hl (p (c w)) hs hL y z) hC).trans_eq (by ring))
  intro w g C hg hLip x
  have hC := (abs_nonneg _).trans (hg (p x))
  apply Observation.near
  intro u hu
  unfold err
  split
  · have h₀ := abs_sub _ _ |>.trans (add_le_add (hg (p x)) (hg (P.output l s (p (c w)) u)))
    exact h₀.trans (by nlinarith [mul_nonneg hη.le hC])
  · rename_i hn
    rw [add_zero]
    have hm := P.proximity hl (p (c w)) (p x) ht ((le_of_not_gt hn).trans hr) u hu
    refine (hLip _ _).trans ((mul_le_mul_of_nonneg_left hm (mul_nonneg hM hC)).trans ?_)
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right he hC

end Lattice

end SharpMetricCotype.Endpoint
