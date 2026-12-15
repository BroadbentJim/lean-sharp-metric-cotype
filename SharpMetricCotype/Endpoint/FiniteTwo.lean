import SharpMetricCotype.Endpoint.Reader
import SharpMetricCotype.Endpoint.TwoParams

/-! An unconditional finite family, with a real inverse error parameter w. -/
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

namespace Square
open Observation
variable {r w : ℝ} {n b T : ℕ} [NeZero (4*b)]

omit [NeZero (4*b)] in
lemma slope_fit (hw : 1 ≤ w) (hfit : growth w ^ (2^T : ℕ) ≤ (b:ℝ)) (j : ℕ) (hj : j < T) :
    4*w*slope w j ≤ (b:ℝ) := by
  have h := growth_ge hw
  calc
    _ ≤ growth w*slope w j := mul_le_mul_of_nonneg_right h (zero_le_one.trans (slope_ge hw j))
    _ = growth w ^ (2^j : ℕ) := by
      rw [slope,← pow_succ',Nat.sub_add_cancel (show 1 ≤ 2^j by exact Nat.one_le_pow _ _ (by decide))]
    _ ≤ _ := (pow_le_pow_right₀ (by linarith : 1 ≤ growth w)
      (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) hj.le)).trans hfit

theorem finite_two (hn : (n:ℝ) ≤ (b:ℝ)^2) (hw : 1 ≤ w)
    (hr : 0 < r) (hr' : r ≤ 3/4) (hfit : 0 < T → growth w ^ (2^T : ℕ) ≤ (b:ℝ)) :
    Nonempty (Piece n (4*b) 2 (liftCost/r) (202*(1/w+r^T) + 4*(6/w))) := by
  have hw0 : 0 < w := by linarith
  have hb' := NeZero.pos (4*b)
  have hb : 1 ≤ (b:ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have hb0 : 0 < (b:ℝ) := by linarith
  let k := ⌈b*w⌉₊
  have hk1 : b*w ≤ (k:ℝ) := Nat.le_ceil _
  have hk2 : (k:ℝ) ≤ 2*b*w := by
    unfold k
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ b*w),one_le_mul_of_one_le_of_one_le hb hw]
  have hk : 0 < k := by exact_mod_cast (show (0:ℝ) < k by nlinarith)
  let P := box n b
  let p : Torus n (4*b) → Grid n b := code
  let B := Lattice.kernel hk (fun x => P.z (p x))
  let F := fun j => B.tests p P.d (slope w j / b)
  refine two_piece F (by positivity) hr hr' (by positivity) ?_ ?_ ?_
  · intro j hj
    have hH := slope_ge hw j
    obtain ⟨l,s,R,τ,hl,hR,hR',ht,hr₀,hs,he⟩ :=
      smoothing_params hw hH hk hk2 (slope_fit hw (hfit (by omega : 0 < T)) j hj)
    unfold F
    rw [slope_step]
    exact P.lift p hk hl (by positivity) hR hR' ht hr₀ hs
      (by unfold growth;positivity) (by positivity) he
  · intro x j
    unfold F
    rw [show slope w 0 = 1 by simp [slope]]
    exact reader B x j

  intro x u j hj f hf
  let y := x + ternary (4*b) u
  have hH := slope_ge hw j
  have hS : size (B.root y - B.root x) ≤ 5/w := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (Lattice.kernel_dist hk (fun x => P.z (p x)) y x).trans ?_
    refine (mul_le_mul_of_nonneg_left (disp_short x u)
      (by positivity : 0 ≤ 10/(k:ℝ)^2)).trans ?_
    calc
      _ ≤ 10/(b*w)^2 * (2*(b:ℝ)^2) := by gcongr
      _ ≤ _ := by field_simp;norm_num
  have hM : slope w j / b ≤ 1/w := by
    rw [div_le_div_iff₀ hb0 hw0]
    nlinarith [slope_fit hw (hfit (by omega : 0 < T)) j hj,mul_pos hw0 (zero_lt_one.trans_le hH)]
  refine (B.short (M := slope w j / b) (p := p) (d := P.d) (by positivity) hf y x
      dist_nonneg).trans ?_
  exact (add_le_add hS (mul_le_mul hM (short x u) dist_nonneg (by positivity))).trans_eq (by ring)

end Square

end SharpMetricCotype.Endpoint
