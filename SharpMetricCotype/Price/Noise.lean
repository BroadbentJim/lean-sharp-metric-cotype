import SharpMetricCotype.Price.Grids
import SharpMetricCotype.Price.Higher

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open MeasureTheory Gaussian
namespace Noise

variable {Z J : Type} [MeasurableSpace Z] [Fintype J]

def Shift (ν : Measure Z) (x y : Z → Z) (d : ℝ) : Prop :=
  ∃ (T U : Z → Z) (f g : Z → ℝ) (E : ℝ),
    Tilt ν T f ∧ Tilt ν U g ∧ (∀ z, x (T z) = y z) ∧
    (∀ z, f z/2 = -E + g z) ∧ E ≤ d^2/8

lemma product {ν : Measure Z} [IsProbabilityMeasure ν] {x y : J → Z → Z}
    {d : J → ℝ} {D : ℝ} (hs : ∀ j, Shift ν (x j) (y j) (d j))
    (h : ∑ j, d j ^ 2 ≤ D^2) :
    Shift (Measure.pi fun _ : J => ν) (fun z j => x j (z j)) (fun z j => y j (z j)) D := by
  unfold Shift at hs
  choose T U f g E ht hu he ha hb using hs
  refine ⟨_,_,_,_,∑ j, E j,Tilt.product _ _ _ ht,Tilt.product _ _ _ hu,?_,?_,?_⟩
  · intro z; funext j; exact he j _
  · intro z
    simp only [sum_div,ha,sum_add_distrib,sum_neg_distrib]
  · refine (sum_le_sum fun j _ => hb j).trans ?_
    rw [← sum_div]
    exact div_le_div_of_nonneg_right h (by norm_num)

lemma variation {ν : Measure Z} [IsProbabilityMeasure ν] {x y : Z → Z} {d : ℝ}
    (hs : Shift ν x y d) (hd : 0 ≤ d) (hx : Measurable x) (p : Z → ℝ)
    (hm : Measurable p) (hp : ∀ z, |p z| ≤ 1) :
    |(∫ z, p (y z) ∂ν) - ∫ z, p (x z) ∂ν| ≤ d := by
  obtain ⟨T,U,f,g,E,ht,hu,he,ha,hb⟩ := hs
  apply le_of_forall_gt_imp_ge_of_dense
  intro a h
  have hw := Gaussian.compare ht hu (hd.trans_lt h)
    (hb.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hd h.le 2) (by norm_num)))
    ha (fun z => p (x z)) (hm.comp hx) (fun z => hp _)
  simpa only [he] using hw

structure Channel (A : ℝ) where
  Z : Type
  [meas : MeasurableSpace Z]
  ν : Measure Z
  [prob : IsProbabilityMeasure ν]
  d : Z → Z → ℝ
  nn : ∀ z w, 0 ≤ d z w
  draw : ℝ → Z → Z
  measurable : ∀ x, Measurable (draw x)
  lip : ∀ x y z, d (draw x z) (draw y z) ≤ A*|y-x|
  shift : ∀ x y, Shift ν (draw x) (draw y) (A*|y-x|)

attribute [instance] Channel.meas Channel.prob

def leaf : Channel 1 where
  Z := ℝ
  ν := normal 1
  d x y := |y-x|
  nn _ _ := abs_nonneg _
  draw x z := z+x
  measurable x := measurable_id.add_const x
  lip _ _ _ := by simp
  shift x y := by
    refine ⟨_,_,_,_,(y-x)^2/8,tilt_real zero_lt_one (y-x),
      tilt_real zero_lt_one ((y-x)/2),?_,?_,?_⟩
    · intro z;ring
    · intro z;unfold ratio;ring
    · simp

abbrev double {A L τ : ℝ} (R : Channel A) (ha : 0 ≤ A) (hl : 2 < L) (ht : 0 < τ) :
    Channel (A*L) :=
  let P := Grids.factor L * τ
  let φ := Grids.raw P L τ
  have hp := (Grids.geometry hl ht (P:=P) rfl).1
  { Z := Bool → R.Z
    ν := Measure.pi fun _ : Bool => R.ν
    d := fun z w => ∑ b, R.d (z b) (w b)
    nn := fun _ _ => sum_nonneg fun _ _ => R.nn _ _
    draw := fun x z b => R.draw (φ b x) (z b)
    measurable := fun x => Measurable.of_eval (fun b =>
      (R.measurable (φ b x)).comp (measurable_pi_apply b))
    lip := by
      intro x y z
      refine (sum_le_sum fun b _ => R.lip (φ b x) (φ b y) (z b)).trans ?_
      rw [← mul_sum,mul_assoc]
      exact mul_le_mul_of_nonneg_left (Grids.joint hl hp τ x y) ha
    shift := by
      intro x y
      refine product (fun b => R.shift (φ b x) (φ b y)) ?_
      have hb := mul_le_mul_of_nonneg_left (Grids.joint hl hp τ x y) ha
      rw [mul_sum,← mul_assoc] at hb
      refine le_trans ?_ (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hb 2)
      rw [Fintype.sum_bool,Fintype.sum_bool,add_sq]
      dsimp [φ]
      linarith only [show 0 ≤ 2*(A*|Grids.raw P L τ true y-Grids.raw P L τ true x|)*
        (A*|Grids.raw P L τ false y-Grids.raw P L τ false x|) by positivity] }

end Noise

end SharpMetricCotype.Price
