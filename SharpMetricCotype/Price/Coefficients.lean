import SharpMetricCotype.Price.Window

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Filter Topology Real
namespace Moving
variable {c d l ε T u J C z : ℝ}

def lower (C z : ℝ) := (sqrt (z^2+3*h C)-z)/3
def upperRate (C z : ℝ) := sqrt (z^2+a C)-z

lemma roots (hC : sqrt 2 < C) (hz : 0 ≤ z) :
    0 < lower C z ∧ 0 < upperRate C z := by
  have hh := hp hC
  have ha := ap hC
  have h1 : z < sqrt (z^2+3*h C) := by rw [Real.lt_sqrt hz];linarith
  have h2 : z < sqrt (z^2+a C) := by rw [Real.lt_sqrt hz];linarith
  exact ⟨div_pos (sub_pos.mpr h1) (by norm_num),sub_pos.mpr h2⟩

lemma inside (hC : sqrt 2 < C) (hz : 0 ≤ z) {A B : ℝ}
    (hl : A < lower C z) (hu : upperRate C z < B) :
    ∃ c d e : ℝ, 0 < c ∧ 0 < d ∧ 0 < e ∧ A ≤ c*h C-e ∧ d*a C+e ≤ B ∧
    2*c*z+(3*h C*c^2+e) < 1 ∧ 1 < 2*d*z+a C*d^2 := by
  have hh := hp hC
  have ha := ap hC
  obtain ⟨h1,h2⟩ := roots hC hz
  obtain ⟨y,hy,hy'⟩ := exists_between (max_lt hl h1)
  obtain ⟨w,hw,hw'⟩ := exists_between hu
  have hyp := (le_max_right A (0:ℝ)).trans_lt hy
  have hwp := h2.trans hw
  let c := y/h C
  let d := w/a C
  have hc : 0 < c := div_pos hyp hh
  have hd : 0 < d := div_pos hwp ha
  have he : c*h C = y := div_mul_cancel₀ _ hh.ne'
  have hf : d*a C = w := div_mul_cancel₀ _ ha.ne'
  have hi : 2*c*z+3*h C*c^2 < 1 := by
    have ht : 3*y+z < sqrt (z^2+3*h C) := by unfold lower at hy'; linarith
    rw [Real.lt_sqrt (by positivity)] at ht
    rw [← he] at ht
    apply lt_of_mul_lt_mul_left _ hh.le
    linarith
  have hj : 1 < 2*d*z+a C*d^2 := by
    have ht : sqrt (z^2+a C) < w+z := by unfold upperRate at hw;linarith
    rw [Real.sqrt_lt (by positivity) (by positivity)] at ht
    rw [← hf] at ht
    apply lt_of_mul_lt_mul_left _ ha.le
    linarith
  let e := min (min (y-A) (B-w)) ((1-(2*c*z+3*h C*c^2))/2)
  have he' := (le_max_left A (0:ℝ)).trans_lt hy
  have ep : 0 < e := lt_min (lt_min (sub_pos.mpr he') (sub_pos.mpr hw'))
    (by linarith)
  have h3 : e ≤ min (y-A) (B-w) := min_le_left _ _
  have h4 : e ≤ (1-(2*c*z+3*h C*c^2))/2 := min_le_right _ _
  exact ⟨c,d,e,hc,hd,ep,by linarith [h3.trans (min_le_left _ _)],
    by linarith [h3.trans (min_le_right _ _)],by linarith,hj⟩

variable {M : ℕ → ℕ} [∀ n, NeZero (M n)]
def normalised (C : ℝ) (M : ℕ → ℕ) [∀ n, NeZero (M n)] (n : ℕ) :=
  log (sidePrice C n (M n))/sqrt (Jn n)

lemma squeeze (hC : sqrt 2 < C) (hz : 0 ≤ z) (hv : valid M)
    (hs : Tendsto (fun n => offset n (M n)/sqrt (Jn n)) atTop (𝓝 z))
    {A B : ℝ} (hl : A < lower C z) (hu : upperRate C z < B) :
    ∀ᶠ n in atTop, A ≤ normalised C M n ∧ normalised C M n ≤ B := by
  obtain ⟨c,d,e,hc,hd,he,ha,hb,hi,hj⟩ := inside hC hz hl hu
  have ht : Tendsto Jn atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1,hv,
    (Real.tendsto_sqrt_atTop.comp ht).eventually (bounds hC hc hd he),
    ((hs.const_mul (2*c)).add_const (3*h C*c^2+e)).eventually (gt_mem_nhds hi),
    ((hs.const_mul (2*d)).add_const (a C*d^2)).eventually (lt_mem_nhds hj)]
    with n hn hM hw hlo hup
  have hJ : 0 < Jn n := Real.log_pos (by exact_mod_cast hn)
  have hp := Real.sqrt_pos.mpr hJ
  let t := sqrt (Jn n)
  have hq : t^2 = Jn n := Real.sq_sqrt hJ.le
  have h1 : 2*c*t*offset n (M n)+(3*h C*c^2+e)*t^2 ≤ Jn n := by
    have h := mul_le_mul_of_nonneg_right hlo.le (sq_nonneg t)
    change (2*c*(offset n (M n)/t)+_)*t^2 ≤ 1*t^2 at h
    rw [add_mul,show 2*c*(offset n (M n)/t)*t^2 = 2*c*t*offset n (M n) by
      have : 0 < t := hp
      field_simp] at h
    linarith
  have h2 : Jn n ≤ 2*d*t*offset n (M n)+a C*(d*t)^2 := by
    have h := mul_le_mul_of_nonneg_right hup.le (sq_nonneg t)
    change 1*t^2 ≤ (2*d*(offset n (M n)/t)+_)*t^2 at h
    rw [add_mul,show 2*d*(offset n (M n)/t)*t^2 = 2*d*t*offset n (M n) by
      have : 0 < t := hp
      field_simp] at h
    linarith
  obtain ⟨h3,h4⟩ := hw n (M n) (by omega) hM.1 hM.2 h1 h2
  exact ⟨(le_div_iff₀ hp).mpr ((mul_le_mul_of_nonneg_right ha hp.le).trans h3),
    (div_le_iff₀ hp).mpr (h4.trans (mul_le_mul_of_nonneg_right hb hp.le))⟩

theorem moving_coefficients (hC : sqrt 2 < C) (hz : 0 ≤ z) (hv : valid M)
    (hs : Tendsto (fun n => offset n (M n)/sqrt (Jn n)) atTop (𝓝 z)) :
    lower C z ≤ liminf (normalised C M) atTop ∧
    liminf (normalised C M) atTop ≤ limsup (normalised C M) atTop ∧
    limsup (normalised C M) atTop ≤ upperRate C z := by
  have h1 : lower C z-1 < lower C z := by linarith
  have h2 : upperRate C z < upperRate C z+1 := by linarith
  have h := squeeze hC hz hv hs h1 h2
  have hh := isBoundedUnder_of_eventually_le (h.mono fun _ h => h.2)
  have hg := isBoundedUnder_of_eventually_ge (h.mono fun _ h => h.1)
  exact ⟨le_of_forall_lt_imp_le_of_dense fun _ ha =>
    le_liminf_of_le hh.isCoboundedUnder_ge ((squeeze hC hz hv hs ha h2).mono fun _ h => h.1),
    liminf_le_limsup hh hg,le_of_forall_gt_imp_ge_of_dense fun _ ha =>
      limsup_le_of_le hg.isCoboundedUnder_le ((squeeze hC hz hv hs h1 ha).mono fun _ h => h.2)⟩

end Moving

end SharpMetricCotype.Price
