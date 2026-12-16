import SharpMetricCotype.Price.TwoLengths
import SharpMetricCotype.Price.Reduction

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Endpoint Lower Bits
namespace Two
open Square
variable {n b K : ℕ} [NeZero b] {r l β C : ℝ}

def fit (n b K : ℕ) (l : ℝ) :=
  let r := (l^K)⁻¹
  let β := Real.sqrt n / b / r
  (count l β r K (K-1):ℝ)*r^2 ≤ n

theorem far_levels (hn : 0 < n) (hr : 1 ≤ r) (hl : 0 < l) (hu : l < 1)
    (hb : 0 < β) (hk : 0 < K) (x : Torus n (4*b)) (j : Fin n) :
    1 ≤ (1-l) * total l β K (levels walk hr l β K) tv (diff (x+axis (4*b) j) x) := by
  apply long_budget hl hu hb.le (tv_nn _)
  intro i _
  apply far_read
  unfold width
  split
  · exact count_one hl hu hb hr hk _
  · simp [Idx]; omega

theorem near_levels (hr : 1 ≤ r) (hl : 0 < l) (hu : l < 1) (hb : 0 < β)
    (hk : 0 < K) (hβ : β ≤ l^K) (he : β = Real.sqrt n / b / r)
    (he' : l^K * (Real.sqrt n / b) = β)
    (hfit : (count l β r K (K-1):ℝ)*r^2 ≤ n)
    (x : Torus n (4*b)) (u : Fin n → Option Bool) :
    (1-l) * total l β K (levels walk hr l β K) tv (diff (x+ternary (4*b) u) x) ≤ 11*β := by
  apply short_budget hl hu hb.le
  · intro i hi
    unfold levels width
    rw [ite_eq_left hi]
    refine (sparse_read x u hr ?_).trans_eq (by rw [he])
    exact le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (count_mono hl hu hb hr hk hβ (by omega : i ≤ K-1) (by omega)))
      (sq_nonneg _)) hfit
  · simp only [levels,width,lt_self_iff_false,ite_false]
    exact (mul_le_mul_of_nonneg_left (full_read x u hr)
      (pow_nonneg hl.le K)).trans_eq (by linarith only [he'])
  · rw [diff,tv_smul,abs_of_pos (by positivity)]
    exact (mul_le_of_le_one_left (tv_nn _) (inv_le_one_of_one_le₀
      (Real.one_le_sqrt.mpr (by norm_num)))).trans (tv_delta _ _)

end Two

open Two

theorem two_piece {C : ℝ} {n b K : ℕ} [NeZero b] (hC : Real.sqrt 2 < C) (hk : 0 < K)
    (hn : 0 < n) (hb : Real.sqrt n ≤ b) (hf : fit n b K (Real.sqrt 2/C)) :
    Nonempty (FinitePiece n (4*b) 2 C (edgeCost 2 (11*(Real.sqrt 2/C)^K) n b)) := by
  have hc : 0 < C := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).trans hC
  let l := Real.sqrt 2/C
  have hl : 0 < l := by unfold l; positivity
  have hu : l < 1 := (div_lt_one hc).mpr hC
  let r := (l^K)⁻¹
  have hr : 1 ≤ r := one_le_inv₀ (by positivity) |>.mpr (pow_le_one₀ hl.le hu.le)
  let β := Real.sqrt n / b / r
  have hb0 := NeZero.pos b
  have hβ : 0 < β := by unfold β; positivity
  have he : l^K * (Real.sqrt n / b) = β := by unfold β r; rw [div_inv_eq_mul,mul_comm]
  have hb' : β ≤ l^K := by
    rw [← he]
    exact mul_le_of_le_one_right (by positivity)
      ((div_le_one (by exact_mod_cast NeZero.pos b : 0 < (b:ℝ))).mpr hb)
  have hA : Real.sqrt 2 = C*l := by unfold l; field_simp
  let N := levels (Two.walk (n:=n) (b:=b)) hr l β K
  let _ : Norm (Torus n (4*b) → ℝ) := ⟨total l β K N tv⟩
  have core := poolCore K hl hu hβ (semi (Two.walk (n:=n) (b:=b)) hr l β K) variation
  let f := fun x : Torus n (4*b) => (1-l) • ((Real.sqrt 2)⁻¹ • delta x)
  refine ⟨Price.bundle core (Two.first _ hr hl hu hβ hk hc.le hA) f ?_ ?_⟩
  · intro x j
    unfold f
    rw [← smul_sub,← smul_sub]
    have h := core.norm_smul (1-l) (diff (x + axis (4*b) j) x)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hu.le)] at h
    exact (far_levels hn hr hl hu hβ hk x j).trans_eq h.symm
  · intro x u
    unfold f
    rw [← smul_sub,← smul_sub]
    have h := core.norm_smul (1-l) (diff (x + ternary (4*b) u) x)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hu.le)] at h
    refine h.trans_le ((near_levels hr hl hu hβ hk hb' rfl he hf x u).trans_eq ?_)
    rw [← he, edgeCost,← Real.sqrt_eq_rpow]
    unfold l
    ring

end SharpMetricCotype.Price
