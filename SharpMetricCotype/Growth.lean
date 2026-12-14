module

public import SharpMetricCotype.Advance
public import SharpMetricCotype.Iteration

@[expose] public section
noncomputable section
namespace SharpMetricCotype
open MeasureTheory ProbabilityTheory Finset Enflo
open scoped ENNReal BigOperators
universe u
variable {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {k n m : ℕ} {h K A q : ℝ}

namespace Flow
variable (T : Flow k Y) {x y : Y} {i : Fin k}

def modulus (t h : ℝ) (i : Fin k) (y : Y) (D : ℝ) : Prop :=
  ∀ a : ℤ, ‖T.tr (spike i a) y - y‖ * h ≤ (|(a:ℝ)| + h*t)*D

def nextD (h K D w : ℝ) := h*w + (2*firstMoment)*K + (2*(firstMoment+2))*D

theorem improve {t w D : ℝ} (ht : 1 ≤ t) (hw : 1 ≤ w) (hh : h = w*t)
    (hy : T.hull x i y) (hl : LipLat (T.path x) K) (hK : 0 ≤ K) (hd : 0 ≤ D)
    (hy' : T.modulus t w i y D) :
    T.modulus t h i (T.avg h (omitAt i) y)
      (nextD h K D ‖score h (T.path x) i‖) := by
  have hw0 : 0 < w := by linarith
  have hh1 : 1 ≤ h := hh.symm ▸ one_le_mul_of_one_le_of_one_le hw ht
  have hh0 : 0 < h := by linarith
  have hc := T.change_one (i := i) (y := y) hh1 (div_nonneg hd hw0.le)
    (fun a => by rw [← mul_div_assoc, le_div_iff₀ hw0, hh]; exact hy' a)
  let u := T.avg h id y
  let v := T.avg h (omitAt i) y
  let P := h*‖score h (T.path x) i‖ + 2*firstMoment*K
  let Q := 2*(firstMoment+2)*D
  have hm := firstMoment_nonneg
  have hp : 0 ≤ P := by unfold P; positivity
  have hq : 0 ≤ Q := by unfold Q; positivity
  have hu : ‖T.tr (spike i 1) u - u‖ * h ≤ P := by
    refine (mul_le_mul_of_nonneg_right (T.gain hy hl hh0 hK) hh0.le).trans ?_
    unfold P
    exact le_of_eq (by field_simp)
  have hv : 2 * ‖v-u‖ ≤ t*Q := by
    refine (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    unfold Q
    rw [hh]
    exact le_of_eq (by field_simp)
  intro a
  have ha := abs_nonneg (a:ℝ)
  have ht0 : 0 ≤ t := by linarith
  have hu' := mul_le_mul_of_nonneg_left hu ha
  have hv' := mul_le_mul_of_nonneg_right hv hh0.le
  have hd' : ‖T.tr (spike i a) v - v‖ ≤ |(a:ℝ)| * ‖T.tr (spike i 1) u - u‖ + 2 * ‖v-u‖ := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (T.tr (spike i a) v) (T.tr (spike i a) u) v
    rw [← map_sub, T.iso] at h1
    have h2 := norm_sub_le_norm_sub_add_norm_sub (T.tr (spike i a) u) u v
    rw [norm_sub_rev u v] at h2
    linarith only [h1,h2,T.walk u i a]
  change ‖T.tr (spike i a) v - v‖ * h ≤ (|(a:ℝ)| + h*t)*(P+Q)
  linarith only [mul_le_mul_of_nonneg_right hd' hh0.le, hu', hv',
    mul_nonneg ha hq, mul_nonneg (mul_nonneg hh0.le ht0) hp]

end Flow
end SharpMetricCotype
