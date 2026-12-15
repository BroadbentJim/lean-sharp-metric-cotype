import SharpMetricCotype.Ranks.Law
noncomputable section
open Finset MeasureTheory Real
open scoped BigOperators Topology
namespace SharpMetricCotype.Ranks

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {ρ T : ℝ}

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b c w : ℝ}

lemma Q_bounds (hρ : 0 < ρ) (x : ℝ) : 0 ≤ Q ρ x ∧ Q ρ x ≤ 1 := by
  rcases le_total 0 x with h|h
  · rw [Q_right h]
    exact ⟨by positivity,by linarith [exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr h) hρ.le)]⟩
  rw [Q_left h]
  constructor <;> linarith [exp_pos (x/ρ),exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg h hρ.le)]

lemma Q_anti (hρ : 0 < ρ) : Antitone (Q ρ) := by
  intro x y h
  rcases le_total y 0 with hy|hy
  · rw [Q_left hy,Q_left (h.trans hy)]
    gcongr
  rcases le_total 0 x with hx|hx
  · rw [Q_right hx,Q_right hy];gcongr
  rw [Q_left hx,Q_right hy]
  linarith [exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hx hρ.le),
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy) hρ.le)]

lemma Q_scale (hρ : 0 < ρ) {x y : ℝ} (h : x ≤ y) :
    Q ρ x ≤ exp ((y-x)/ρ)*Q ρ y := by
  rcases le_total 0 x with hx|hx
  · rw [Q_right hx,Q_right (hx.trans h),← mul_div_assoc,← Real.exp_add]
    exact le_of_eq (by congr 2;ring)
  have neg (z : ℝ) (hz : z ≤ 0) (hxz : x ≤ z) :
      Q ρ x ≤ exp ((z-x)/ρ)*Q ρ z := by
    have h1 : exp (z/ρ) = exp ((z-x)/ρ)*exp (x/ρ) := by rw [← exp_add];congr 1;ring
    have h2 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hz hρ.le)
    have h3 : 1 ≤ exp ((z-x)/ρ) :=
      Real.one_le_exp_iff.mpr (div_nonneg (sub_nonneg.mpr hxz) hρ.le)
    rw [Q_left hx,Q_left hz]
    have h4 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hx hρ.le)
    linarith only [h1,mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h2),
      mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)]
  rcases le_total y 0 with hy|hy
  · exact neg _ hy h
  refine (neg _ le_rfl hx).trans_eq ?_
  rw [Q_zero,Q_right hy,← mul_div_assoc,← mul_div_assoc,← exp_add]
  ring_nf

lemma Q_move (hρ : 0 < ρ) {x y d : ℝ} (h : |y-x| ≤ d) (hd : d/ρ ≤ 1) :
    |Q ρ y-Q ρ x| ≤ 2*(d/ρ)*Q ρ x := by
  have hd0 := (abs_nonneg _).trans h
  have hb : exp (d/ρ) ≤ 1+2*(d/ρ) := by
    have h1 := div_nonneg hd0 hρ.le
    have h2 := Real.abs_exp_sub_one_le (by rwa [abs_of_nonneg h1] : |d/ρ| ≤ 1)
    rw [abs_of_nonneg h1] at h2
    linarith [le_abs_self (exp (d/ρ)-1)]
  have e {u v : ℝ} (hu : u ≤ v) (hh : v-u ≤ d) :
      Q ρ u-Q ρ v ≤ 2*(d/ρ)*Q ρ v := by
    have h1 : exp ((v-u)/ρ) ≤ 1+2*(d/ρ) :=
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hh hρ.le)).trans hb
    linarith only [(Q_scale hρ hu).trans (mul_le_mul_of_nonneg_right h1 (Q_bounds hρ _).1)]
  rcases le_total y x with h1|h1
  · rw [abs_of_nonneg (sub_nonneg.mpr (Q_anti hρ h1))]
    exact e h1 (by linarith [abs_le.mp h])
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Q_anti hρ h1))]
  exact (e h1 (abs_le.mp h).2).trans (mul_le_mul_of_nonneg_left (Q_anti hρ h1) (by positivity))

def increment (ρ a b w : ℝ) := ∫ z in (a-w)..(b-w), Q ρ z

lemma tail_integral {X : Type} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (f : X → ℝ) (hf : Measurable f) (a w : ℝ) (hb : 0 ≤ b) (q : ℝ → ℝ)
    (h : ∀ r, a-w ≤ r → ν.real {z | r < f z} = q r) :
    (∫ z, excess a b (w+f z) ∂ν) = ∫ z in (a-w)..(a-w+b), q z := by
  let g := fun z => excess a b (w+f z)
  have hg : Integrable g ν := bounded ν (by unfold g excess;fun_prop)
    (a := b) fun z => by rw [abs_of_nonneg (excess_bounds hb _).1];exact (excess_bounds hb _).2
  rw [hg.integral_eq_integral_meas_lt (Filter.Eventually.of_forall fun z => (excess_bounds hb _).1)]
  have he : Set.EqOn (fun r => ν.real {z | r < g z})
      ((Set.Iio b).indicator (fun r => q (a-w+r))) (Set.Ioi 0) := by
    intro r hr
    change 0 < r at hr
    by_cases hh : r < b
    · rw [Set.indicator_of_mem (show r ∈ Set.Iio b from hh),← h _ (by linarith)]
      apply congrArg ν.real
      ext z
      simp only [Set.mem_ofPred_eq,g,excess,lt_min_iff,hh,true_and,lt_max_iff,hr.not_gt,false_or]
      constructor <;> intro hz <;> linarith
    rw [Set.indicator_of_notMem (show r ∉ Set.Iio b from hh)]
    have h0 : {z | r < g z} = ∅ := Set.eq_empty_of_forall_notMem fun z =>
      not_lt_of_ge ((excess_bounds hb _).2.trans (le_of_not_gt hh))
    simp [h0]
  rw [setIntegral_congr_fun measurableSet_Ioi he,setIntegral_indicator measurableSet_Iio,
    Set.Ioi_inter_Iio,← integral_Icc_eq_integral_Ioo,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_comp_add_left,add_zero]

lemma excess_eq {f : ℝ → ℝ} (hf : Measurable f)
    (h : ∀ a, μ.real {z | a < f z} = Q ρ a) (ha : a ≤ b) (w : ℝ) :
    (∫ z, excess a (b-a) (w+f z) ∂μ) = increment ρ a b w := by
  rw [tail_integral μ f hf a w (sub_nonneg.mpr ha) (Q ρ) (fun r _ => h r),
    show a-w+(b-a) = b-w by ring]
  rfl

lemma increment_deriv (ρ a b w : ℝ) :
    HasDerivAt (increment ρ a b) (Q ρ (a-w)-Q ρ (b-w)) w := by
  let F (u : ℝ) := ∫ z in (0:ℝ)..u, Q ρ z
  have hc := Q_cont ρ
  have he : increment ρ a b = fun t => F (b-t)-F (a-t) := by
    ext t; unfold F increment
    linarith only [intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (0:ℝ) (a-t)) (hc.intervalIntegrable (a-t) (b-t))]
  have hd (x : ℝ) : HasDerivAt (fun t => F (x-t)) (Q ρ (x-w)*(-1)) w := by
    have ht : HasDerivAt F (Q ρ (x-w)) (x-w) :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    exact ht.comp w (show HasDerivAt (fun t => x-t) (-1) w by
      simpa using (hasDerivAt_id' w).const_sub x)
  rw [he,show Q ρ (a-w)-Q ρ (b-w) = Q ρ (b-w)*(-1)-Q ρ (a-w)*(-1) by ring]
  exact (hd b).sub (hd a)

end SharpMetricCotype.Ranks
