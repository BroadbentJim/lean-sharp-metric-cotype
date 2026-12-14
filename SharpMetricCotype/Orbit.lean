module

public import SharpMetricCotype.Rounded
public import SharpMetricCotype.EvenShifts

@[expose] public section

noncomputable section
namespace SharpMetricCotype
open Finset Enflo MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

variable {n m b : ℕ} {X : Type*} [NormedAddCommGroup X]
  {q r : ℝ}

def displacement (m : ℕ) (a : Fin n → ℤ) (ε : Cube n) : Torus n m :=
  fun i => if ε i then 2 * (a i : ZMod m) else -(2 * (a i : ZMod m))

theorem disp_sub (a c : Fin n → ℤ) (ε : Cube n) :
    displacement m a ε - displacement m c ε = displacement m (a-c) ε := by
  funext i
  cases he : ε i <;> simp [displacement, he] <;> ring

theorem disp_abs (a : Fin n → ℤ) (ε : Cube n) :
    displacement m a ε = evenStep m (fun i => (a i).natAbs)
      (reverseOn (fun i => a i < 0) ε) := by
  funext i
  by_cases hi : a i < 0
  · have hh : ((a i).natAbs : ℤ) = -a i := by omega
    have hc := congrArg (fun z : ℤ => (z : ZMod m)) hh
    simp only [Int.cast_natCast, Int.cast_neg] at hc
    cases he : ε i <;> simp [displacement, evenStep, reverseOn, hi, he, hc]
  · have hh : ((a i).natAbs : ℤ) = a i := by omega
    have hc := congrArg (fun z : ℤ => (z : ZMod m)) hh
    simp only [Int.cast_natCast] at hc
    cases he : ε i <;> simp [displacement, evenStep, reverseOn, hi, he, hc]

variable [NeZero m]

theorem disp_cost (hq : 1 ≤ q) (f : Torus n m → X) (hr : 0 ≤ r)
    (a : Fin n → ℤ) (ha : ∀ i, |(a i : ℝ)| ≤ r) :
    (𝔼 ε, cost q f (displacement m a ε)) ≤
      r^q * ((3:ℝ)^q * (short q f + short q f)) := by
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
  · exact (even_cost hq f _ hh _ hb).trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
        (Nat.floor_le hr) hq'.le) (by positivity))
  · have hz (ε : Cube n) : evenStep m (fun i => (a i).natAbs) ε = 0 := by
      funext i
      have hi := hb i
      simp [evenStep, show (a i).natAbs = 0 by omega]
    simp only [hz, cost, add_zero, sub_self, norm_zero, Real.zero_rpow hq'.ne', Fintype.expect_const]
    positivity

abbrev Sample (n m : ℕ) := Cube n × Torus n m

abbrev Samples (q : ℝ) (n m : ℕ) (X : Type*) :=
  PiLp (ENNReal.ofReal q) (fun _ : Sample n m => X)

def orbit (q : ℝ) (f : Torus n m → X) (a : Fin n → ℤ) : Samples q n m X :=
  WithLp.toLp _ (fun w => f (w.2 + displacement m a w.1))

theorem orbit_bdd (q : ℝ) (f : Torus n m → X) :
    ∃ A : ℝ, ∀ a, ‖orbit q f a‖ ≤ A := by
  let N := fun g : Sample n m → Torus n m =>
    ‖(WithLp.toLp (ENNReal.ofReal q) (f ∘ g) : Samples q n m X)‖
  obtain ⟨A,hA⟩ := (Set.finite_range N).bddAbove
  exact ⟨A, fun a => hA (Set.mem_range_self (f := N)
    (fun w => w.2 + displacement m a w.1))⟩

def orbitConstant (q : ℝ) (f : Torus n m → X) :=
  ((Fintype.card (Sample n m) : ℝ) * (3^q * (short q f + short q f)))^(1/q)

theorem orbit_lip (hq : 1 ≤ q) (f : Torus n m → X) (a c : Fin n → ℤ)
    (hr : 0 ≤ r) (hd : ∀ i, |(a i : ℝ) - (c i : ℝ)| ≤ r) :
    ‖orbit q f a - orbit q f c‖ ≤ orbitConstant q f * r := by
  have hq' : 0 < q := by linarith
  let V := orbit q f a - orbit q f c
  have he (ε : Cube n) :
      (𝔼 x, ‖V (ε,x)‖^q) = cost q f (displacement m (a-c) ε) := by
    rw [← disp_sub]
    have ht := mean_shift (displacement m c ε)
      (fun x => ‖f (x + (displacement m a ε - displacement m c ε)) - f x‖^q)
    simp only [add_assoc, add_sub_cancel] at ht
    exact ht
  have hm : (𝔼 w, ‖V w‖^q) ≤ r^q * (3^q * (short q f + short q f)) := by
    rw [← univ_product_univ, expect_product]
    simp_rw [he]
    exact disp_cost hq f hr (a-c) (by simpa using hd)
  rw [expect_eq_sum_div_card, card_univ, div_le_iff₀ (by positivity)] at hm
  have hc := short_nonneg q f
  have hp := ENNReal.toReal_ofReal hq'.le
  change ‖V‖ ≤ _
  rw [PiLp.norm_eq_sum (hp.symm ▸ hq' : 0 < (ENNReal.ofReal q).toReal), hp]
  refine (Real.rpow_le_rpow (by positivity) hm (by positivity : 0 ≤ 1/q)).trans ?_
  rw [mul_assoc, mul_comm (3^q * _), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hr, mul_one_div_cancel hq'.ne', Real.rpow_one, mul_comm]
  exact le_rfl

end SharpMetricCotype
