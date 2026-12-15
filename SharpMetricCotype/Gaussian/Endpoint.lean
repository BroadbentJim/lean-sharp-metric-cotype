import SharpMetricCotype.Gaussian.Affinity
import SharpMetricCotype.Endpoint.Box
noncomputable section
open Finset Real MeasureTheory
open scoped BigOperators Topology
namespace SharpMetricCotype.Gaussian.Square
open Endpoint Endpoint.Observation
variable {I S Ω : Type} [Fintype I] [Fintype S] [Nonempty S] [Fintype Ω]
    {r R η : ℝ} {X : S → I → ℝ}

open Endpoint.Lattice
variable {Z : Type} [DecidableEq I] [Fintype Z] {l s : ℕ} {τ M L : ℝ}
theorem Data.lift (P : Box Z I) (p : S → Z)
    (A : Data r (fun x => realPoint (P.z (p x))) Ω)
    (hk : 0 < r) (hl : 0 < l) (hη : 0 < η)
    (hR : exp (-R^2/(8*r^2)) ≤ η^2/2)
    (ht : 0 < τ) (hr : 16*R^2 ≤ s*τ^2)
    (hs : 80*(s:ℝ) ≤ (L/2)^2 * (l:ℝ)^2)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (he : M * (τ + 2*l) ≤ 2*η) :
    TwoLift (A.obs.tests p P.d M) (A.obs.tests p P.d L) η := by
  let B := A.obs
  apply smooth_lift
  intro a ha
  let X := fun x => realPoint (P.z (p x))
  let bad (x y : S) := 16*R^2 < disp (X x) (X y)
  let : DecidableRel bad := fun x y => inferInstanceAs (Decidable (16*R^2 < disp (X x) (X y)))
  obtain ⟨c,hc⟩ := B.select hη ha bad A.score (A.beat hk hR)
  let err (x : S) (w : Ω) :=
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


end SharpMetricCotype.Gaussian.Square
