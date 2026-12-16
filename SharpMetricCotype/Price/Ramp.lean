import SharpMetricCotype.Basic

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

namespace Grids

variable {P h L x y : ℝ}

def ramp (P L h t : ℝ) :=
  let m := (⌊t/h⌋:ℝ)
  m*P + min P (L*(t-m*h))

lemma cell (hh : 0 < h) (x : ℝ) :
    ∃ m : ℤ, m*h ≤ x ∧ x < (m+1:ℝ)*h :=
  ⟨⌊x/h⌋,(le_div_iff₀ hh).mp (Int.floor_le _),(div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)⟩

lemma ramp_at (hh : 0 < h) {m : ℤ} (hx : m*h ≤ x) (hx' : x < (m+1:ℝ)*h) (P L : ℝ) :
    ramp P L h x = m*P + min P (L*(x-m*h)) := by
  have he : ⌊x/h⌋ = m :=
    Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hh).mpr hx,(div_lt_iff₀ hh).mpr hx'⟩
  simp only [ramp,he]

lemma ramp_inc (hh : 0 < h) (hp : 0 < P) (hl : 0 < L) (hs : P ≤ L*h) (hxy : x ≤ y) :
    0 ≤ ramp P L h y - ramp P L h x ∧ ramp P L h y - ramp P L h x ≤ L*(y-x) := by
  obtain ⟨m,hm,hm'⟩ := cell hh x
  obtain ⟨n,hn,hn'⟩ := cell hh y
  rw [ramp_at hh hm hm',ramp_at hh hn hn']
  by_cases h : m = n
  · subst n
    have he := mul_le_mul_of_nonneg_left hxy hl.le
    simp only [min_def]
    split_ifs <;> constructor <;> linarith
  have h1 : (m:ℝ) + 1 ≤ n := by
    have hmn : (m:ℝ) < n + 1 := (mul_lt_mul_iff_left₀ hh).mp (by linarith)
    have : m < n + 1 := by exact_mod_cast hmn
    exact_mod_cast (show m+1 ≤ n by omega)
  have hm1 := mul_nonneg (by linarith : 0 ≤ (n:ℝ)-m-1) (sub_nonneg.mpr hs)
  have hm2 := mul_nonneg (by linarith : 0 ≤ (n:ℝ)-m-1) hp.le
  have hn0 := mul_nonneg hl.le (sub_nonneg.mpr hn)
  have hh0 := mul_le_mul_of_nonneg_left hm'.le hl.le
  simp only [min_def]
  split_ifs <;> constructor <;> linarith

lemma stagger (hp : 0 < P) (hl : 2 < L) (x : ℝ) :
    ramp P L P x + ramp P L P (x-P/2) = ramp P L (P/2) x := by
  have hh : 0 < P/2 := by positivity
  obtain ⟨m,hm,hm'⟩ := cell hp x
  rw [ramp_at hp hm hm']
  by_cases h : x < m*P + P/2
  · rw [ramp_at hp (m:=m-1) (by push_cast; linarith) (by push_cast; linarith),
      ramp_at hh (m:=2*m) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast
    rw [min_eq_left (show P ≤ L*(x-P/2-((m:ℝ)-1)*P) by
      nlinarith [mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ L)]),
      show 2*(m:ℝ)*(P/2) = m*P by ring]
    ring
  · rw [ramp_at hp (m:=m) (by linarith) (by linarith),
      ramp_at hh (m:=2*m+1) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast
    rw [min_eq_left (show P ≤ L*(x-m*P) by
      nlinarith [mul_le_mul_of_nonneg_left (le_of_not_gt h) (by linarith : 0 ≤ L)]),
      show x-(2*(m:ℝ)+1)*(P/2) = x-P/2-m*P by ring]
    ring

end Grids

end SharpMetricCotype.Price
