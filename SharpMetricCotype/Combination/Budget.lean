import SharpMetricCotype.Endpoint.Caps
import SharpMetricCotype.Combination.Two
noncomputable section
open Finset Enflo Real
open scoped BigOperators
namespace SharpMetricCotype.Transport
open Endpoint Lower

open MeasureTheory
variable {S : Type} [Fintype S] {q α r η : ℝ} {K T : ℕ}

def twice (P : Profile S) : Profile S where
  test u := P.test (if u < 1 then 0 else u*2)
  off := by intro u f hu; simp only [ite_eq_left hu]; exact P.off zero_lt_one
  mono := by
    intro u v f h
    apply P.mono
    split_ifs <;> linarith

lemma twice_bound (P : Profile S) (ha : 0 < α) (μ : S → ℝ) :
    (twice P).level α μ ≤ 2^α * P.level α μ := by
  unfold Profile.level
  rw [← mass_scale α (by norm_num : (0:ℝ) < 2)]
  apply integral_mono_ae ((twice P).integrable ha μ) (P.int ha (by norm_num) μ)
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with u hu
  change 0 < u at hu
  refine mul_le_mul_of_nonneg_left (P.increasing μ (a := if u < 1 then 0 else u*2) ?_) (density_nn _ hu)
  split <;> linarith

def cotypePrice (α r : ℝ) := 2 * 2^α / r

theorem budget (P : ℕ → Profile S)
    (hq : 2 < q) (hr : 0 < r) (hr' : r < 1) (hη : 0 < η) (hK : K ≤ T)
    (herr : 4*η * ((η⁻¹)^(1-2/q)) * liftCost ≤ (1-r)/4 * r^K)
    (he : ∀ j < K, ∀ u, 0 < u →
      Profile.Lift (P j) (twice (P (j+1))) (P K) liftCost (4*η) η⁻¹ u)
    (hl : ∀ j, K ≤ j → P j = P K)
    (htop : ∀ u, 0 < u → Profile.Lift (P K) (P K) (P K) liftCost 0 1 u)
    {k : ℕ} (μ : Fin k → S → ℝ) :
    let α := 1-2/q
    let w := 10*r^T/α
    let N := fun i => (P i).level α
    (∑ i, totalNorm w r T N (μ i) ^ q) ^ (1/q) ≤
      cotypePrice α r * signed μ (totalNorm w r T N) := by
  intro α w N
  have ha : 0 < α := sub_pos.mpr ((div_lt_one (by linarith : 0 < q)).mpr hq)
  have hw : 0 < w := by unfold w; positivity
  have hc := liftCost_pos
  have h2 : 1 ≤ (2:ℝ)^α := Real.one_le_rpow (by norm_num) ha.le
  have h1 : 0 < 1-r := by linarith
  have hd : 0 ≤ (1-r)/4 := by positivity
  refine hierarchy (T := T) (A := liftCost*2^α) (B := 1/α) (b := 0) (d := (1-r)/4)
    N hq.le hr hr' hw.le (by positivity) (by positivity) le_rfl
    (by unfold cotypePrice; positivity) hd (fun i => (P i).nn _) ((P T).upper ha) ?_ ?_ ?_ μ
  · rw [zero_div,add_zero]
    refine le_trans (b := 2*w) ?_ (mul_le_mul_of_nonneg_right ?_ hw.le)
    · unfold w
      field_simp
      nlinarith [cost_le]
    exact (le_div_iff₀ hr).mpr (by linarith)
  · rw [show (1-r)/4/(1-r) = 1/4 by field_simp, cotypePrice,div_add' _ _ _ hr.ne']
    exact div_le_div_of_nonneg_right (by nlinarith [cost_le]) hr.le
  intro t ht hts v j hj
  have hv (i : ℕ) : 0 ≤ signed v (N i) := expect_nonneg fun _ _ => (P i).nn _ _
  have hlate : weighted q t v (N K) ≤ liftCost * signed v (N K) :=
    Profile.late ha hc.le ht hts v htop
  rw [zero_mul,zero_add]
  rcases lt_or_ge j K with hjk|hjk
  · have hi := (P j).integrate (H := twice (P (j+1))) (E := P K) (b := 4*η) (c := 0)
      (A := liftCost) ha (inv_pos.mpr hη) zero_lt_one ht v
    simp only [zero_mul,add_zero] at hi
    refine (hi (fun u hu => Profile.one hc.le (by positivity) ht hts v (he j hjk u hu))).trans
      (add_le_add ?_ ?_)
    · rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hc.le
      unfold signed
      rw [mul_expect]
      exact expect_le_expect fun _ _ => twice_bound _ ha _
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hlate (by positivity : 0 ≤ 4*η * (η⁻¹)^α)).trans ?_
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right herr (hv K)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (one_level hr.le hK hv) hd
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hd (series_nn hr.le _ hv)))
  dsimp only [N]
  rw [hl j hjk, hl (j+1) (by omega)]
  exact hlate.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le h2) (hv K))


end SharpMetricCotype.Transport
