module

public import SharpMetricCotype.Chain
public import SharpMetricCotype.Orbit

@[expose] public section
noncomputable section
namespace SharpMetricCotype
open MeasureTheory ProbabilityTheory Finset Enflo
open scoped ENNReal BigOperators
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {k n m d s : ℕ} {q C : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]

variable [NeZero m]

omit [NormedSpace ℝ X] [Fact (1 ≤ ENNReal.ofReal q)] in
theorem sample_moment (hq : 1 ≤ q) (V : Samples q n m X) :
    (𝔼 w, ‖V w‖^q) = ‖V‖^q / (Fintype.card (Sample n m) : ℝ) := by
  have hq' : 0 < q := by linarith
  have hp := ENNReal.toReal_ofReal hq'.le
  rw [expect_eq_sum_div_card, card_univ, PiLp.norm_eq_sum
    (hp.symm ▸ hq' : 0 < (ENNReal.ofReal q).toReal), hp, ← Real.rpow_mul (by positivity),
    one_div_mul_cancel hq'.ne', Real.rpow_one]

theorem sample_type (hq : 1 ≤ q) (hC : 0 ≤ C) (hc : HasCotype X q C) :
    MomentType (Samples q n m X) q C := by
  intro b v
  have he (σ : Cube b) (w : Sample n m) :
      rademacherSum v σ w = rademacherSum (fun i => v i w) σ := by
    let L : Samples q n m X →L[ℝ] X := PiLp.proj _ _ w
    change L (rademacherSum v σ) = _
    unfold rademacherSum
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    cases σ i <;> simp [L]
  have hp : 0 < q := by linarith
  have H := expect_le_expect (s := univ) (fun w : Sample n m => fun _ =>
    hc.moment hp hC (fun i => v i w))
  simp_rw [← he] at H
  rw [expect_sum_comm,← mul_expect,expect_comm] at H
  simp_rw [sample_moment hq] at H
  rw [← sum_div,expect_eq_sum_div_card,← sum_div, div_right_comm,← mul_div_assoc,
    div_le_div_iff_of_pos_right (by positivity)] at H
  rw [expect_eq_sum_div_card]
  exact H

def reindex (e : Equiv.Perm (Sample n m)) (hq : 1 ≤ q) :
    Samples q n m X →ₗᵢ[ℝ] Samples q n m X where
  toFun y := WithLp.toLp _ (fun w => y (e w))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' y := by
    have hp : 0 < (ENNReal.ofReal q).toReal := by rw [ENNReal.toReal_ofReal (by linarith)]; linarith
    rw [PiLp.norm_eq_sum hp, PiLp.norm_eq_sum hp]
    exact congrArg (fun a : ℝ => a ^ (1/(ENNReal.ofReal q).toReal))
      (Equiv.sum_comp e (fun w => ‖y w‖^(ENNReal.ofReal q).toReal))

def liftLat (d : ℕ) (a : Lat k) : Lat (k*d) :=
  fun j => a (finProdFinEquiv.symm j).1

def move (m d : ℕ) (a : Lat k) : Equiv.Perm (Sample (k*d) m) where
  toFun w := (w.1, w.2 + displacement m (liftLat d a) w.1)
  invFun w := (w.1, w.2 - displacement m (liftLat d a) w.1)
  left_inv w := by simp
  right_inv w := by simp

def sampleFlow (k d m : ℕ) [NeZero m] (hq : 1 ≤ q) :
    Flow k (Samples q (k*d) m X) where
  tr a := (reindex (move m d a) hq).toContinuousLinearMap
  zero y := by
    ext w
    change y (move m d 0 w) = y w
    have hz : displacement m (liftLat d (0 : Lat k)) w.1 = 0 := by
      ext i; simp [displacement,liftLat]
    simp [move,hz]
  add a b y := by
    ext w
    change y (move m d b (move m d a w)) = y (move m d (a+b) w)
    have he : displacement m (liftLat d (a+b)) w.1 =
        displacement m (liftLat d a) w.1 + displacement m (liftLat d b) w.1 := by
      ext i
      cases h : w.1 i <;> simp [displacement,liftLat,h] <;> ring
    simp [move,he,add_assoc]
  iso a y := (reindex (move m d a) hq).norm_map y

def basePoint (q : ℝ) (f : Torus n m → X) : Samples q n m X :=
  WithLp.toLp _ (fun w => f w.2)

theorem sample_lip (hq : 1 ≤ q) (f : Torus (k*d) m → X) :
    LipLat ((sampleFlow k d m hq).path (basePoint q f)) (orbitConstant q f) := by
  intro a c r hr hd
  exact orbit_lip hq f (liftLat d a) (liftLat d c) hr (fun j => hd _)

end SharpMetricCotype
