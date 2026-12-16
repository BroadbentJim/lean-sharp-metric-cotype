import SharpMetricCotype.Price.Even
import SharpMetricCotype.Transport

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

variable {n m k d : ℕ} {X : Type*} [NormedAddCommGroup X] [NeZero m] {q r : ℝ}

theorem sharpDisp (hq : 1 ≤ q) (f : Torus n m → X) (hr : 0 ≤ r)
    (a : Fin n → ℤ) (ha : ∀ i, |(a i : ℝ)| ≤ r) :
    (𝔼 ε, cost q f (displacement m a ε)) ≤
      (2*r)^q * short q f := by
  have hc := short_nonneg q f
  have hq' : 0 < q := by linarith
  have hb (i : Fin n) : (a i).natAbs ≤ ⌊r⌋₊ := by
    apply Nat.le_floor
    simpa using ha i
  simp_rw [disp_abs]
  rw [Fintype.expect_equiv (reverseOn (fun i => a i < 0))
    (fun ε => cost q f (evenStep m (fun i => (a i).natAbs)
      (reverseOn (fun i => a i < 0) ε)))
    (fun ε => cost q f (evenStep m (fun i => (a i).natAbs) ε)) (fun _ => rfl)]
  by_cases hh : 0 < ⌊r⌋₊
  · exact (sharpEven hq f _ hh _ hb).trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left (Nat.floor_le hr) (by norm_num)) hq'.le) (by positivity))
  · have hz (ε : Cube n) : evenStep m (fun i => (a i).natAbs) ε = 0 := by
      funext i
      have hi := hb i
      simp [evenStep, show (a i).natAbs = 0 by omega]
    simp only [hz, cost, add_zero, sub_self, norm_zero, Real.zero_rpow hq'.ne', Fintype.expect_const]
    positivity

def height (q : ℝ) (f : Torus n m → X) :=
  ((Fintype.card (Sample n m) : ℝ) * short q f)^(1/q)

theorem sharpOrbit (hq : 1 ≤ q) (f : Torus n m → X) (a c : Fin n → ℤ)
    (hr : 0 ≤ r) (hd : ∀ i, |(a i : ℝ) - (c i : ℝ)| ≤ r) :
    ‖orbit q f a - orbit q f c‖ ≤ 2 * height q f * r := by
  have hq' : 0 < q := by linarith
  let V := orbit q f a - orbit q f c
  have he (ε : Cube n) :
      (𝔼 x, ‖V (ε,x)‖^q) = cost q f (displacement m (a-c) ε) := by
    rw [← disp_sub]
    have ht := mean_shift (displacement m c ε)
      (fun x => ‖f (x + (displacement m a ε - displacement m c ε)) - f x‖^q)
    simp only [add_assoc, add_sub_cancel] at ht
    exact ht
  have hm : (𝔼 w, ‖V w‖^q) ≤ (2*r)^q * short q f := by
    rw [← univ_product_univ, expect_product]
    simp_rw [he]
    exact sharpDisp hq f hr (a-c) (by simpa using hd)
  rw [expect_eq_sum_div_card, card_univ, div_le_iff₀ (by positivity)] at hm
  have hc := short_nonneg q f
  have hp := ENNReal.toReal_ofReal hq'.le
  change ‖V‖ ≤ _
  rw [PiLp.norm_eq_sum (hp.symm ▸ hq' : 0 < (ENNReal.ofReal q).toReal), hp]
  refine (Real.rpow_le_rpow (by positivity) hm (by positivity : 0 ≤ 1/q)).trans ?_
  rw [mul_assoc, mul_comm (short q f), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity : 0 ≤ 2*r), mul_one_div_cancel hq'.ne', Real.rpow_one]
  unfold height
  exact le_of_eq (by ring)

variable [NormedSpace ℝ X] [Fact (1 ≤ ENNReal.ofReal q)]

theorem sharpSample (hq : 1 ≤ q) (f : Torus (k*d) m → X) :
    LipLat ((sampleFlow k d m hq).path (basePoint q f)) (2 * height q f) := by
  intro a c r hr hd
  exact sharpOrbit hq f (liftLat d a) (liftLat d c) hr (fun j => hd _)

end SharpMetricCotype.Price
