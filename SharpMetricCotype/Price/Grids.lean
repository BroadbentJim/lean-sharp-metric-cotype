import SharpMetricCotype.Price.Ramp

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

namespace Grids
variable {P L τ : ℝ}

def factor (L : ℝ) := 4/(1/2-1/L)
def offset (P : ℝ) (b : Bool) := if b then P/2 else 0
def raw (P L τ : ℝ) (b : Bool) (x : ℝ) :=
  offset P b + ramp P L P (x-(P/4+2*τ)-offset P b)

lemma geometry (hl : 2 < L) (ht : 0 < τ) (hP : P = factor L * τ) :
    0 < P ∧ L*(P/2-4*τ) = P ∧ P/4+2*τ ≤ P/2 := by
  have h0 : 0 < 1/2-1/L := by
    rw [sub_pos,div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hp : 0 < P := by rw [hP]; unfold factor; positivity
  have he : L*(P/2-4*τ) = P := by
    rw [hP]; unfold factor; field_simp; ring
  exact ⟨hp,he,by nlinarith⟩

lemma joint (hl : 2 < L) (hp : 0 < P) (τ x y : ℝ) :
    ∑ b : Bool, |raw P L τ b y - raw P L τ b x| ≤ L * |y-x| := by
  suffices ∀ x y : ℝ, x ≤ y →
      ∑ b : Bool, |raw P L τ b y - raw P L τ b x| ≤ L * |y-x| by
    rcases le_total x y with h|h
    · exact this x y h
    · simpa only [abs_sub_comm (raw _ _ _ _ x),abs_sub_comm x y] using this y x h
  intro u v h
  let a := P/4+2*τ
  have hx (t : ℝ) : raw P L τ false t + raw P L τ true t =
      P/2 + ramp P L (P/2) (t-a) := by
    rw [← stagger hp hl]
    simp [raw,offset,a]; ring
  have hn (b : Bool) : 0 ≤ raw P L τ b v - raw P L τ b u := by
    rw [raw,raw,add_sub_add_left_eq_sub]
    exact (ramp_inc hp hp (by linarith) (by nlinarith) (by linarith)).1
  rw [Fintype.sum_bool,abs_of_nonneg (hn true),abs_of_nonneg (hn false),
    abs_of_nonneg (sub_nonneg.mpr h)]
  have he := (ramp_inc (by positivity : 0 < P/2) hp (by linarith : 0 < L)
    (by nlinarith) (by linarith : u-a ≤ v-a)).2
  linarith only [hx u,hx v,he]

lemma plateau (hl : 2 < L) (ht : 0 < τ) (hP : P = factor L * τ)
    (m : ℤ) (b : Bool) (x : ℝ)
    (hx : |x-(m*P+offset P b)| ≤ P/4+2*τ) :
    raw P L τ b x = m*P+offset P b := by
  obtain ⟨hp,he,ha⟩ := geometry hl ht hP
  rw [abs_le] at hx
  let u := x-(P/4+2*τ)-offset P b
  change offset P b + ramp P L P u = _
  by_cases h : u = m*P
  · rw [ramp_at hp (m:=m) (by linarith) (by linarith),h,sub_self,mul_zero,
      min_eq_right hp.le]
    ring
  have hh : u < m*P := lt_of_le_of_ne (by unfold u; linarith) h
  have hh' : P/2-4*τ ≤ u - ((m:ℝ)-1)*P := by unfold u; linarith
  rw [ramp_at hp (m:=m-1) (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  rw [min_eq_left (he.symm.trans_le (mul_le_mul_of_nonneg_left hh' (by linarith)))]
  ring

theorem flat (hl : 2 < L) (ht : 0 < τ) (hP : P = factor L * τ) (c : ℝ) :
    ∃ b : Bool, ∀ x : ℝ, |x-c| ≤ 2*τ → raw P L τ b x = raw P L τ b c := by
  obtain ⟨hp,_,_⟩ := geometry hl ht hP
  obtain ⟨m,hm,hm'⟩ := cell hp c
  obtain ⟨b,i,h⟩ : ∃ (b : Bool) (i : ℤ), |c-(i*P+offset P b)| ≤ P/4 := by
    by_cases h : c ≤ m*P+P/4
    · exact ⟨false,m,by simp [offset,abs_le]; constructor <;> linarith⟩
    by_cases h' : c ≤ m*P+3*P/4
    · exact ⟨true,m,by simp [offset,abs_le]; constructor <;> linarith⟩
    exact ⟨false,m+1,by simp [offset,abs_le]; constructor <;> linarith⟩
  exact ⟨b,fun x hx => (plateau hl ht hP i b x
    ((abs_sub_le _ c _).trans (by linarith))).trans (plateau hl ht hP i b c (by linarith)).symm⟩

lemma movement (hl : 2 < L) (ht : 0 < τ) (hP : P = factor L * τ)
    (b : Bool) (x : ℝ) : |raw P L τ b x - x| ≤ 2*P := by
  obtain ⟨hp,he,ha⟩ := geometry hl ht hP
  obtain ⟨m,hm,hm'⟩ := cell hp (x-(P/4+2*τ)-offset P b)
  rw [raw,ramp_at hp hm hm',abs_le]
  have hi := mul_nonneg (by linarith : 0 ≤ L) (sub_nonneg.mpr hm)
  simp only [min_def]
  split_ifs <;> constructor <;> linarith

end Grids

end SharpMetricCotype.Price
