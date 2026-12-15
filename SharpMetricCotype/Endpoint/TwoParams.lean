import SharpMetricCotype.Endpoint.BoxLift

/-! The lattice parameters in units of the integer grid. -/
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

namespace Square
variable {w b H : ℝ} {k : ℕ}

def growth (w : ℝ) := 65536 * w^5
def slope (w : ℝ) (j : ℕ) := growth w ^ (2^j-1 : ℕ)

lemma growth_ge (hw : 1 ≤ w) : 4*w ≤ growth w := by
  have h := pow_le_pow_right₀ hw (show 1 ≤ 5 by norm_num)
  rw [pow_one] at h; unfold growth;linarith

lemma slope_ge (hw : 1 ≤ w) (j : ℕ) : 1 ≤ slope w j :=
  one_le_pow₀ (show 1 ≤ growth w from by linarith [growth_ge hw])

lemma slope_step (w : ℝ) (j : ℕ) :
    slope w (j+1) = growth w * (slope w j)^2 := by
  have hh : 2^(j+1)-1 = 1 + (2^j-1)*2 := by
    have h : 0 < 2^j := by positivity
    rw [pow_succ];omega
  unfold slope
  rw [hh,pow_add,pow_mul,pow_one]

theorem smoothing_params (hw : 1 ≤ w) (hH : 1 ≤ H)
    (hk : 0 < k) (hk' : (k:ℝ) ≤ 2*b*w) (hB : 4*w*H ≤ b) :
    ∃ (l s : ℕ) (R τ : ℝ), 0 < l ∧ R*(1/w)^2 = 4*(2*k) ∧ 0 < R ∧ 0 < τ ∧
      16*R^2 ≤ s*τ^2 ∧
      80*(s:ℝ) ≤ (growth w * H^2 / b / 2)^2 * (l:ℝ)^2 ∧
      H/b * (τ + 2*l) ≤ 2*(1/w) := by
  have hw0 : 0 < w := by linarith
  have hH0 : 0 < H := by linarith
  have hb : 0 < b := lt_of_lt_of_le (by positivity) hB
  let R := 8*k*w^2
  let τ := b / (4*w*H)
  let l := ⌈τ⌉₊
  let s := ⌈(256*H*w^4)^2⌉₊
  have ht : 1 ≤ τ := (one_le_div (by positivity)).mpr hB
  have ht' : 0 < τ := by linarith
  have hl : τ ≤ (l:ℝ) := Nat.le_ceil _
  have hl' : (l:ℝ) ≤ 2*τ := by unfold l;linarith [Nat.ceil_lt_add_one ht'.le]
  have hs : (256*H*w^4)^2 ≤ (s:ℝ) := Nat.le_ceil _
  refine ⟨l,s,R,τ,by exact_mod_cast (show (0:ℝ) < l by linarith),
    by unfold R;field_simp;ring, by unfold R; positivity,ht',?_,?_,?_⟩
  · have hR : 4*R ≤ 256*H*w^4*τ := by
      unfold R τ
      calc
        _ ≤ 4*(8*(2*b*w)*w^2) := by gcongr
        _ = _ := by field_simp;ring
    rw [show 16*R^2 = (4*R)^2 by ring]
    exact (pow_le_pow_left₀ (by unfold R;positivity) hR 2).trans
      ((mul_pow _ _ _).le.trans (mul_le_mul_of_nonneg_right hs (sq_nonneg _)))
  · have hu : (s:ℝ) ≤ 65537 * H^2 * w^8 := by
      have h1 : 1 ≤ H^2 * w^8 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hH) (one_le_pow₀ hw)
      unfold s
      linarith [Nat.ceil_lt_add_one (sq_nonneg (256*H*w^4))]
    calc
      _ ≤ 80*(65537*H^2*w^8) := by gcongr
      _ ≤ (growth w*H^2/b/2)^2 * τ^2 := by
        unfold growth τ
        field_simp
        norm_num
      _ ≤ _ := by gcongr
  calc
    _ ≤ H/b * (τ+2*(2*τ)) := by gcongr
    _ ≤ _ := by unfold τ;field_simp;norm_num

end Square

end SharpMetricCotype.Endpoint
