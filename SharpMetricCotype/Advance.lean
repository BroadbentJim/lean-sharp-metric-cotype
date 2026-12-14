module

public import SharpMetricCotype.Flows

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

theorem gain (hy : T.hull x i y) (hl : LipLat (T.path x) K)
    (hh : 0 < h) (hK : 0 ≤ K) :
    ‖T.tr (spike i 1) (T.avg h id y) - T.avg h id y‖ ≤
      ‖score h (T.path x) i‖ + (1/h)*(firstMoment*(K*2)) := by
  let L := (T.tr (spike i 1)).comp (T.avg h id) - T.avg h id
  have hc (a : Lat k) : L (T.tr a x) = T.tr a (L x) := by
    simp only [L, sub_apply, ContinuousLinearMap.comp_apply, T.commute,
      map_sub,T.add,add_comm a]
  refine (T.transfer hy L hc).trans ?_
  have he : L x = meanBox h (fun a => T.path x (a + spike i 1)) - meanBox h (T.path x) := by
    change T.tr (spike i 1) (T.avg h id x) - T.avg h id x = _
    rw [avg_apply, ← (T.tr (spike i 1)).integral_comp_comm (T.avg_int h id x)]
    simp only [meanBox,path,id_eq,T.add,add_comm (spike i 1)]
  rw [he, add_comm]
  refine (norm_le_norm_sub_add _ (score h (T.path x) i)).trans (add_le_add_left ?_ _)
  exact coord_error (G := T.path x) (fun _ => (T.iso _ _).le) hh (by positivity)
    (fun a c hc => hl a c 2 (by norm_num) hc) i

omit [CompleteSpace Y] in
theorem change_one (hh : 1 ≤ h) {D : ℝ} (hd : 0 ≤ D)
    (hy : ∀ a : ℤ, ‖T.tr (spike i a) y - y‖ ≤ (|(a:ℝ)|+h)*D) :
    ‖T.avg h (omitAt i) y - T.avg h id y‖ ≤ h * (firstMoment + 2) * D := by
  have hh' : 0 ≤ h := by linarith
  rw [avg_apply, avg_apply, ← integral_sub (T.avg_int h (omitAt i) y) (T.avg_int h id y)]
  have hi := (((coord_int i).abs.add (integrable_const 2)).const_mul h).mul_const D
  have he : (∫ z, h*(|z i|+2)*D ∂law k) = h * (firstMoment + 2) * D := by
    have hp := measurePreserving_eval (fun _ => gauss) i
    have hw := integral_map hp.measurable.aemeasurable (f := fun x : ℝ => |x|)
      (by rw [hp.map_eq]; exact gauss_int.abs.aestronglyMeasurable)
    rw [hp.map_eq] at hw
    rw [integral_mul_const, integral_const_mul, integral_add (coord_int i).abs (integrable_const _),
      integral_const, probReal_univ, one_smul]
    exact congrArg (fun v => h*(v+2)*D) hw.symm
  rw [← he]
  apply norm_integral_le_of_norm_le hi
  apply Filter.Eventually.of_forall
  intro z
  let a := box h z
  change ‖T.tr (omitAt i a) y - T.tr a y‖ ≤ h*(|z i|+2)*D
  have hs : T.tr a y = T.tr (omitAt i a) (T.tr (spike i (a i)) y) := by
    rw [T.add]
    congr 2
    funext j
    by_cases hj : j = i <;> simp [omitAt, spike,hj]
  rw [hs,← map_sub,T.iso,norm_sub_rev]
  refine (hy (a i)).trans (mul_le_mul_of_nonneg_right ?_ hd)
  have hb : |(a i : ℝ)| ≤ 1 + h*|z i| := by
    simpa [a,box,abs_mul,abs_of_nonneg hh'] using cell_diff (h*z i) 0
  linarith

theorem approximation {t : ℝ} {a : ℕ} (ht : 1 ≤ t) (ha : 0 < a) (hk : (k:ℝ) = t^a)
    (hh : 1 ≤ h) (hy : T.hull x i y) (hl : LipLat (T.path x) K) (hK : 0 ≤ K) :
    ‖T.avg h (omitAt i) y - y‖ ≤ K * (h*t*(2+tailC a)) := by
  have hh' : 0 ≤ h := by linarith
  have ht' : 0 ≤ t := by linarith
  let L := T.avg h (omitAt i) - ContinuousLinearMap.id ℝ Y
  have hc (b : Lat k) : L (T.tr b x) = T.tr b (L x) := by
    simp [L,T.commute]
  refine (T.transfer hy L hc).trans ?_
  obtain ⟨hm,he⟩ := maxBound_int ht ha hk
  have hi := ((integrable_const (1:ℝ)).add (hm.const_mul h)).const_mul K
  change ‖T.avg h (omitAt i) x - x‖ ≤ _
  have hx : T.avg h (omitAt i) x - x =
      ∫ z, T.tr (omitAt i (box h z)) x - x ∂law k := by
    rw [integral_sub (T.avg_int h (omitAt i) x) (integrable_const x), integral_const,
      probReal_univ, one_smul,T.avg_apply]
  rw [hx]
  refine (norm_integral_le_of_norm_le hi ?_).trans ?_
  · apply Filter.Eventually.of_forall
    intro z
    have hp := maxBound_le ht ha z i
    have hz : 0 ≤ maxBound t a z := (abs_nonneg _).trans hp
    change ‖T.tr (omitAt i (box h z)) x - x‖ ≤ K * (1+h*maxBound t a z)
    have hhx : T.path x 0 = x := T.zero x
    have hu := hl (omitAt i (box h z)) 0 (1+h*maxBound t a z) (by positivity)
    rw [hhx] at hu
    apply hu
    intro j
    by_cases hj : j = i
    · simp [omitAt,hj]; positivity
    · have hw := cell_diff (h*z j) 0
      simp only [omitAt, Function.update_of_ne hj,box,Pi.zero_apply,Int.cast_zero,sub_zero]
      simp only [Int.floor_zero,Int.cast_zero,sub_zero,abs_mul,abs_of_nonneg hh'] at hw
      exact hw.trans (by gcongr; exact maxBound_le ht ha z j)
  · simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add (integrable_const _) (hm.const_mul h),
      integral_const,probReal_univ,one_smul,integral_const_mul,he]
    apply mul_le_mul_of_nonneg_left _ hK
    linarith [one_le_mul_of_one_le_of_one_le hh ht]

end Flow
end SharpMetricCotype
