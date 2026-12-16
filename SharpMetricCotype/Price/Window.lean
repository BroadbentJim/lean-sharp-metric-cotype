import SharpMetricCotype.Price.MovingEstimates

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Filter Topology Real
namespace Moving
variable {c d l ε T u J C z : ℝ}

def h (C : ℝ) := log (C/sqrt 2)
def a (C : ℝ) := log (base C)

lemma unit_C (hc : sqrt 2 < C) : 1 ≤ C :=
  (one_le_sqrt.mpr (by norm_num)).trans hc.le
lemma hp (hc : sqrt 2 < C) : 0 < h C :=
  Real.log_pos ((one_lt_div (by positivity : 0 < sqrt 2)).mpr hc)
lemma ap (hc : sqrt 2 < C) : 0 < a C :=
  Real.log_pos (by linarith [base_ge (unit_C hc)])

def offset (n M : ℕ) := log ((M:ℝ)/sqrt n)
def Jn (n : ℕ) := log n

lemma bounds (hC : sqrt 2 < C) (hc : 0 < c) (hd : 0 < d) (he : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ (n M : ℕ) [NeZero M], 0 < n → 4 ∣ M → sqrt n ≤ M →
      2*c*t*offset n M+(3*h C*c^2+ε)*t^2 ≤ Jn n →
      Jn n ≤ 2*d*t*offset n M+a C*(d*t)^2 →
      (c*h C-ε)*t ≤ log (sidePrice C n M) ∧
      log (sidePrice C n M) ≤ (d*a C+ε)*t := by
  have h1 := unit_C hC
  have h2 := hp hC
  have h3 := ap hC
  have h4 : 1 < base C := by linarith [base_ge h1]
  have h5 := zero_lt_one.trans_le h1
  have h6 : 0 < sqrt 2/C := by positivity
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop ((h C+log 55)/ε),
    bill_le h6 ((div_lt_one h5).mpr hC) hc he,log_upper hd he h4]
    with t ht hh hb hl n M _ hn hm hs hlo hup
  have hu : 0 ≤ offset n M :=
    Real.log_nonneg ((one_le_div (by positivity : 0 < sqrt n)).mpr hs)
  have hi := hb.2 _ hu
  rw [one_div,inv_div] at hi
  have hm' := moving_side hC hn hm hs hb.1 (hi.trans hlo) (count_suffices hd ht hu h3.le hup)
  have hr : 0 < (C/sqrt 2)^⌊c*t⌋₊/55 := by positivity
  refine ⟨?_,(Real.log_le_log (hr.trans_le hm'.1) hm'.2).trans hl⟩
  refine le_trans ?_ (Real.log_le_log hr hm'.1)
  rw [Real.log_div (by positivity) (by norm_num),Real.log_pow]
  change _ ≤ (⌊c*t⌋₊:ℝ)*h C-log 55
  linarith only [(div_le_iff₀ he).mp hh,
    mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (c*t)).le h2.le]

variable {M : ℕ → ℕ} [∀ n, NeZero (M n)]
def order (n m : ℕ) := Jn n/(offset n m + sqrt (Jn n))
def valid (M : ℕ → ℕ) := ∀ᶠ n : ℕ in atTop, 4 ∣ M n ∧ sqrt n ≤ M n

omit [∀ n, NeZero (M n)] in
lemma tends (hv : valid M) (hs : Tendsto (fun n => offset n (M n)/Jn n) atTop (𝓝 0)) :
    Tendsto (fun n => order n (M n)) atTop atTop := by
  have ht : Tendsto Jn atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hh := Real.tendsto_sqrt_atTop.comp ht
  have hr : Tendsto (fun n => sqrt (Jn n)/Jn n) atTop (𝓝 0) := by
    refine hh.inv_tendsto_atTop.congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    change (sqrt (Jn n))⁻¹ = _
    field_simp
    rw [Real.sq_sqrt hn.le]
  have hm := hs.add hr
  simp only [add_zero,← add_div] at hm
  have hx : ∀ᶠ n in atTop, 0 < (offset n (M n)+sqrt (Jn n))/Jn n := by
    filter_upwards [ht.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0,hv] with n hn hn' hv'
    have : 0 ≤ offset n (M n) := Real.log_nonneg ((one_le_div (by positivity : 0 < sqrt n)).mpr hv'.2)
    exact div_pos (by positivity) hn
  simpa only [Function.comp_def,inv_div,order] using
    (tendsto_inv_nhdsGT_zero (𝕜:=ℝ)).comp (tendsto_nhdsWithin_iff.mpr ⟨hm,hx⟩)


theorem moving_order (hC : sqrt 2 < C) (hv : valid M)
    (hs : Tendsto (fun n => offset n (M n)/Jn n) atTop (𝓝 0)) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      A*order n (M n) ≤ log (sidePrice C n (M n)) ∧
      log (sidePrice C n (M n)) ≤ B*order n (M n) := by
  have ha := ap hC
  have hh := hp hC
  let c := min (1/4) (1/(12*h C))
  let d := 1+1/a C
  let e := min (1/4) (c*h C/2)
  have hc : 0 < c := by unfold c; positivity
  have hd : 0 < d := by unfold d; positivity
  have he : 0 < e := by unfold e; positivity
  have hc1 : c ≤ 1/4 := min_le_left _ _
  have hc2 := (le_div_iff₀ (by positivity : 0 < 12*h C)).mp
    (show c ≤ 1/(12*h C) from min_le_right _ _)
  have he1 : e ≤ 1/4 := min_le_left _ _
  have he2 : e ≤ c*h C/2 := min_le_right _ _
  have hlow : 3*h C*c^2+e ≤ 1/2 := by nlinarith [mul_le_mul_of_nonneg_left hc2 hc.le]
  have hd1 : 1 ≤ d := by unfold d; exact le_add_of_nonneg_right (by positivity)
  have hd2 : 1 ≤ a C*d^2 := by
    rw [sq,← mul_assoc,show a C*d = a C+1 by unfold d;field_simp]
    exact one_le_mul_of_one_le_of_one_le (by linarith) hd1
  refine ⟨c*h C-e,d*a C+e,by linarith [mul_pos hc hh],by positivity,?_⟩
  have ht := tends hv hs
  filter_upwards [eventually_gt_atTop 1,hv,ht.eventually (eventually_gt_atTop 0),
    ht.eventually (bounds hC hc hd he)] with n hn hv' ho hb
  have hn' : 0 < n := by omega
  let t := order n (M n)
  let u := offset n (M n)
  let J := Jn n
  have hJ : 0 < J := Real.log_pos (by exact_mod_cast hn)
  have hu : 0 ≤ u := Real.log_nonneg ((one_le_div (by positivity : 0 < sqrt n)).mpr hv'.2)
  have ht' : 0 < t := ho
  have eq : t*(u+sqrt J) = J := div_mul_cancel₀ _ (by positivity)
  have htu : t*u ≤ J := by linarith [mul_nonneg ht'.le (Real.sqrt_nonneg J)]
  have ht2 : t^2 ≤ J := by
    rw [← Real.sq_sqrt hJ.le]
    apply pow_le_pow_left₀ ht'.le
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hJ)
    nlinarith only [eq,mul_nonneg ht'.le hu,Real.sq_sqrt hJ.le]
  apply hb n (M n) hn' hv'.1 hv'.2
  · change 2*c*t*u+(3*h C*c^2+e)*t^2 ≤ J
    linarith only [htu,ht2,mul_le_mul_of_nonneg_right hc1 (mul_nonneg ht'.le hu),
      mul_le_mul_of_nonneg_right hlow (sq_nonneg t)]
  change J ≤ 2*d*t*u+a C*(d*t)^2
  linarith only [eq,sq_nonneg (sqrt J-t),Real.sq_sqrt hJ.le,
    mul_le_mul_of_nonneg_right hd1 (mul_nonneg ht'.le hu),
    mul_le_mul_of_nonneg_right hd2 (sq_nonneg t)]

end Moving

end SharpMetricCotype.Price
