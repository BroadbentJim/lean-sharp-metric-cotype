import SharpMetricCotype.Endpoint.ProfileLift
import SharpMetricCotype.Endpoint.AtTwo

/-! Eliminate the early-level error by one application of the late lift.
No supremum of the weights is needed at an intermediate level. -/
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

open Lower
variable {S : Type} [Fintype S]
variable {q A r s b D : ℝ} {K T : ℕ}

def aboveConstant (A r : ℝ) := (5*A + 10*liftCost)/r

theorem profile_cotype (P : ℕ → Profile S)
    (hq : 2 < q) (hA : 0 ≤ A) (hb : 0 ≤ b) (hs : 0 < s) (hD : 0 < D)
    (hr : 0 < r) (hr' : r ≤ 3/4) (hK : K < T)
    (hend : r^T ≤ D^(-(1-2/q)))
    (herr : b * s^(1-2/q) ≤ r^(K+1))
    (he : ∀ j < K, ∀ u, 0 < u → u ≤ D →
      Profile.Lift (P j) (P (j+1)) (P K) A b s u)
    (hl : ∀ j, K ≤ j → j < T → ∀ u, 0 < u →
      Profile.Lift (P j) (P (j+1)) (P K) A 0 1 u)
    {k : ℕ} (μ : Fin k → S → ℝ) :
    let α := 1-2/q
    let w := D^(-α)/α
    let N := fun i => (P i).level α
    (∑ i, totalNorm w r T N (μ i) ^ q) ^ (1/q) ≤
      aboveConstant A r * signed μ (totalNorm w r T N) := by
  intro α w N
  have ha : 0 < α := sub_pos.mpr ((div_lt_one (by linarith : 0 < q)).mpr hq)
  have hw : 0 < w := by unfold w; positivity
  have hc := liftCost_pos
  have h1 : r < 1 := by linarith
  have h2 : 1/(1-r) ≤ 4 := (div_le_iff₀ (by linarith : 0 < 1-r)).mpr (by linarith)
  have h3 : 1 ≤ 1/r := (le_div_iff₀ hr).mpr (by linarith)
  refine hierarchy (A := A) (B := 1/α) (b := liftCost*w) (d := A) N hq.le hr h1 hw.le
    hA (by positivity) (by positivity) (by unfold aboveConstant; positivity) hA
    (fun i => (P i).nn _) ((P T).upper ha) ?_ ?_ ?_ μ
  · have ht : r^T * (1/α) ≤ w := by rw [← mul_div_assoc,mul_one]; exact div_le_div_of_nonneg_right hend ha.le
    calc
      _ ≤ liftCost * (w+w) + liftCost*w*4 := by
        rw [div_eq_mul_one_div (liftCost*w)]
        gcongr
      _ ≤ (5*A + 10*liftCost)*w := by nlinarith [mul_nonneg hA hw.le,mul_pos hc hw]
      _ ≤ aboveConstant A r*w := by
        refine mul_le_mul_of_nonneg_right ?_ hw.le
        exact le_div_iff₀ hr |>.mpr (mul_le_of_le_one_right (by positivity) h1.le)
  · unfold aboveConstant
    rw [div_eq_mul_one_div A r, div_eq_mul_one_div A (1-r), div_eq_mul_one_div (5*A+10*liftCost) r]
    nlinarith only [mul_le_mul_of_nonneg_left h2 hA,mul_le_mul_of_nonneg_left h3 hA,
      mul_nonneg hc.le (by positivity : 0 ≤ 1/r)]
  intro t ht hts v j hj
  have hv (i : ℕ) : 0 ≤ signed v (N i) := expect_nonneg fun _ _ => (P i).nn _ _
  have htv : 0 ≤ signed v tv := expect_nonneg fun _ _ => tv_nn _
  have hlate (i : ℕ) (hi : K ≤ i) (hi' : i < T) :
      weighted q t v (N i) ≤ A * signed v (N (i+1)) :=
    Profile.late ha hA ht hts v (hl i hi hi')
  rcases lt_or_ge j K with hjk|hjk
  · refine (Profile.early ha hA hb hs hD ht hts v (he j hjk)).trans ?_
    apply add_le_add le_rfl
    rw [add_comm, mul_right_comm liftCost (signed v tv)]
    apply add_le_add le_rfl
    rw [← mul_assoc]
    calc
      _ ≤ r^(K+1) * (A * signed v (N (K+1))) :=
        (mul_le_mul_of_nonneg_left (hlate K le_rfl hK) (by positivity : 0 ≤ b*s^α)).trans
          (mul_le_mul_of_nonneg_right herr (mul_nonneg hA (hv _)))
      _ = A * (r^(K+1)*signed v (N (K+1))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (one_level hr.le hK hv) hA
  refine (hlate j hjk hj).trans (le_add_of_nonneg_right (add_nonneg (by positivity) ?_))
  exact mul_nonneg hA (series_nn hr.le _ hv)

end SharpMetricCotype.Endpoint
