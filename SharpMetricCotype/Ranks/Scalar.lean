import SharpMetricCotype.Ranks.Tail
noncomputable section
open Finset MeasureTheory Real
open scoped BigOperators Topology
namespace SharpMetricCotype.Ranks

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {ρ T : ℝ}

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b c w : ℝ}

def award (ρ a w : ℝ) := Q ρ (a-w) + Q ρ (a+w)
def change (ρ a b w : ℝ) :=
  (Q ρ (a-w)-Q ρ (b-w)) - (Q ρ (a+w)-Q ρ (b+w))
def value (ρ a b w : ℝ) := increment ρ a b w + increment ρ a b (-w)

lemma award_min (hρ : 0 < ρ) (ha : 0 ≤ a) (w : ℝ) : award ρ a 0 ≤ award ρ a w := by
  have h (w : ℝ) (hw : 0 ≤ w) : 2*Q ρ a ≤ Q ρ (a-w) + Q ρ (a+w) := by
    rw [Q_right ha,Q_right (add_nonneg ha hw)]
    rcases le_total w a with h|h
    · rw [Q_right (sub_nonneg.mpr h),
        show -(a-w)/ρ = -a/ρ + w/ρ by ring,
        show -(a+w)/ρ = -a/ρ + -(w/ρ) by ring,Real.exp_add,Real.exp_add]
      linarith only [mul_le_mul_of_nonneg_left (add_le_add (add_one_le_exp (w/ρ))
        (add_one_le_exp (-(w/ρ)))) (Real.exp_pos (-a/ρ)).le]
    rw [Q_left (sub_nonpos.mpr h),
      show -(a+w)/ρ = (a-w)/ρ + (-a/ρ+ -a/ρ) by ring,Real.exp_add,Real.exp_add]
    have ha' := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hρ.le)
    have hb' := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hρ.le)
    nlinarith only [sq_nonneg (1-exp (-a/ρ)),mul_nonneg (sub_nonneg.mpr hb')
      (sub_nonneg.mpr ((mul_le_of_le_one_right (exp_pos _).le ha').trans ha'))]
  simp only [award,sub_zero,add_zero]
  rcases le_total 0 w with hw|hw
  · linarith [h w hw]
  have hh := h (-w) (by linarith)
  rw [sub_neg_eq_add,← sub_eq_add_neg] at hh
  linarith

lemma award_eq (hμ : Laplace μ ρ) (ha : 0 ≤ a) (w : ℝ) :
    μ.real {z | a < |w+z|} = award ρ a w := by
  rw [award,← hμ.right,← hμ.left,← measureReal_union]
  · apply congrArg μ.real
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_union,lt_abs]
    constructor <;> rintro (h|h) <;> first | (left;linarith) | (right;linarith)
  · exact Set.disjoint_left.mpr fun z (h : a-w < z) (h' : a+w < -z) => by linarith
  exact measurableSet_lt measurable_const measurable_id.neg

lemma award_bounds (hμ : Laplace μ ρ) (ha : 0 ≤ a) (w : ℝ) :
    0 ≤ award ρ a w ∧ award ρ a w ≤ 1 := by
  rw [← award_eq hμ ha]
  exact ⟨measureReal_nonneg,(measureReal_mono (Set.subset_univ _)).trans (by simp)⟩

lemma change_bound (hρ : 0 < ρ) (hab : a ≤ b) (w : ℝ) :
    |change ρ a b w| ≤ award ρ a w := by
  unfold change award
  rw [abs_le]
  have h := Q_anti hρ
  constructor <;> linarith [(Q_bounds hρ (b-w)).1,(Q_bounds hρ (b+w)).1,
    (Q_bounds hρ (a-w)).1,(Q_bounds hρ (a+w)).1,h (show a-w ≤ b-w by linarith),
    h (show a+w ≤ b+w by linarith)]

lemma value_min (hρ : 0 < ρ) (ha : 0 ≤ a) (hb : a ≤ b) (w : ℝ) :
    value ρ a b 0 ≤ value ρ a b w := by
  have hc := Q_cont ρ
  have he (w : ℝ) : value ρ a b w = ∫ z in a..b, award ρ z w := by
    have h (x : ℝ) : increment ρ a b x = ∫ z in a..b, Q ρ (z-x) := by
      rw [increment,intervalIntegral.integral_comp_sub_right]
    rw [value,h,h,← intervalIntegral.integral_add]
    · simp [award]
    all_goals apply Continuous.intervalIntegrable;fun_prop
  rw [he,he]
  apply intervalIntegral.integral_mono_on hb
  · exact Continuous.intervalIntegrable (by unfold award;fun_prop) _ _
  · exact Continuous.intervalIntegrable (by unfold award;fun_prop) _ _
  intro z hz
  exact award_min hρ (ha.trans hz.1) _

lemma value_deriv (ρ a b w : ℝ) :
    HasDerivAt (value ρ a b) (change ρ a b w) w := by
  have h := (increment_deriv ρ a b w).add ((increment_deriv ρ a b (-w)).comp w
    (hasDerivAt_neg w))
  simpa only [value,change,Function.comp_def,sub_neg_eq_add,mul_neg_one,sub_eq_add_neg,
    neg_neg,Pi.add_def] using! h

lemma value_integral (hμ : Laplace μ ρ) (hab : a ≤ b) (w : ℝ) :
    (∫ z, (excess a (b-a) (w+z) + excess a (b-a) (-(w+z))) ∂μ) =
      value ρ a b w := by
  rw [integral_add]
  · rw [value,← excess_eq measurable_id hμ.right hab,← excess_eq measurable_id.neg hμ.left hab]
    simp [add_comm]
  all_goals
    apply bounded μ (a := b-a) (by unfold excess;fun_prop)
    intro z;rw [abs_of_nonneg (excess_bounds (sub_nonneg.mpr hab) _).1]
    exact (excess_bounds (sub_nonneg.mpr hab) _).2

lemma change_move {d a' b' w' : ℝ} (hρ : 0 < ρ) (hd : 2*d/ρ ≤ 1)
    (ha : |a'-a| ≤ d) (hb : |b'-b| ≤ d) (hw : |w'-w| ≤ d) (hab : a ≤ b) :
    |change ρ a' b' w' - change ρ a b w| ≤ 8*d/ρ*award ρ a w := by
  have h1 := abs_le.mp ha
  have h2 := abs_le.mp hb
  have h3 := abs_le.mp hw
  have h (u v : ℝ) (hu : |v-u| ≤ 2*d) := abs_le.mp (Q_move hρ hu hd)
  have h0 : 0 ≤ 2*(2*d/ρ) := by
    have := (abs_nonneg _).trans ha
    positivity
  have h4 := mul_le_mul_of_nonneg_left (Q_anti hρ (show a-w ≤ b-w by linarith)) h0
  have h5 := mul_le_mul_of_nonneg_left (Q_anti hρ (show a+w ≤ b+w by linarith)) h0
  unfold change award
  rw [abs_le]
  have hm := h (a-w) (a'-w') (by rw [abs_le];constructor <;> linarith)
  have hn := h (a+w) (a'+w') (by rw [abs_le];constructor <;> linarith)
  have hk := h (b-w) (b'-w') (by rw [abs_le];constructor <;> linarith)
  have hl := h (b+w) (b'+w') (by rw [abs_le];constructor <;> linarith)
  rw [show 8*d/ρ = 2*(2*(2*d/ρ)) by ring]
  constructor <;> linarith only [hm,hn,hk,hl,h4,h5]

end SharpMetricCotype.Ranks
