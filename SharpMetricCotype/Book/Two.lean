import SharpMetricCotype.Gaussian.Endpoint
import SharpMetricCotype.Combination.Two
noncomputable section
open Finset Enflo Real
open scoped BigOperators
namespace SharpMetricCotype.Book
open Endpoint Lower Transport
variable {r : ℝ} {T : ℕ}

lemma radius {η R k : ℝ} (hk : 0 < k) (he : 0 < η) (hu : η ≤ 1)
    (h : R*η^2 = 4*(2*k)) : exp (-R^2/(8*k^2)) ≤ η^2/2 := by
  have h1 : R^2*η^4 = 64*k^2 := by
    linear_combination (R*η^2+8*k)*h
  rw [neg_div,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
    (by positivity : 0 ≤ η^2/2))
  have h2 := pow_le_pow_of_le_one he.le hu (by decide : 2 ≤ 4)
  field_simp
  nlinarith only [h1,mul_le_mul_of_nonneg_left h2 (sq_nonneg R),
    mul_nonneg (sq_nonneg k) (sq_nonneg η),sq_nonneg k]

open Endpoint.Square Endpoint.Observation
variable {w : ℝ} {n b : ℕ} [NeZero (4*b)]

theorem finiteTwo (hn : (n:ℝ) ≤ (b:ℝ)^2) (hw : 1 ≤ w)
    (hr : 0 < r) (hr' : r < 1) (hfit : 0 < T → growth w ^ (2^T : ℕ) ≤ (b:ℝ)) :
    Nonempty (Piece n (4*b) 2 (2/r) ((202*(1/w+r^T) + 6/w)/(1-r))) := by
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
  let X := fun x => Lattice.realPoint (P.z (p x))
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  obtain ⟨Ω,hΩ,bins,hunit,hrow⟩ := Gaussian.Square.table hk0 X
  let A : Gaussian.Square.Data (k:ℝ) X Ω := ⟨bins,hunit,hrow⟩
  let B := A.obs
  let F := fun j => B.tests p P.d (slope w j / b)
  refine twoPiece F (by positivity) hr hr' (by positivity) ?_ ?_ ?_
  · intro j hj
    have hH := slope_ge hw j
    obtain ⟨l,s,R,τ,hl,hR,_,ht,hr₀,hs,he⟩ :=
      smoothing_params hw hH hk hk2 (slope_fit hw (hfit (by omega : 0 < T)) j hj)
    unfold F
    rw [slope_step]
    exact A.lift P p hk0 hl (by positivity) (radius hk0 (by positivity) ((div_le_one hw0).mpr hw) hR) ht hr₀ hs
      (by unfold growth;positivity) (by positivity) he
  · intro x j
    unfold F
    rw [show slope w 0 = 1 by simp [Square.slope]]
    exact reader B x j

  intro x u j hj f hf
  let y := x + ternary (4*b) u
  have hH := slope_ge hw j
  have hS : size (B.root y - B.root x) ≤ 5/w := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (A.distance hk0 y x).trans ?_
    refine (div_le_div_of_nonneg_right (disp_short x u)
      (by positivity : 0 ≤ 4*(k:ℝ)^2)).trans ?_
    calc
      _ ≤ (2*(b:ℝ)^2)/(4*(b*w)^2) := by gcongr
      _ ≤ _ := by field_simp;norm_num
  have hM : slope w j / b ≤ 1/w := by
    rw [div_le_div_iff₀ hb0 hw0]
    nlinarith [slope_fit hw (hfit (by omega : 0 < T)) j hj,mul_pos hw0 (zero_lt_one.trans_le hH)]
  refine (B.short (M := slope w j / b) (p := p) (d := P.d) (by positivity) hf y x
      dist_nonneg).trans ?_
  exact (add_le_add hS (mul_le_mul hM (Square.short x u) dist_nonneg (by positivity))).trans_eq (by ring)


variable {β : ℝ}
lemma two (hβ : 0 < β) (hn : 0 < n) (hx : 0 < log n) (hl : 1 ≤ log (log n)) :
    let γ := β
    Nonempty (Piece n (side n) 2 (2*2^γ)
      (edge 2 (price γ/(1-((2:ℝ)^γ)⁻¹)) ((log (log n)/log n)^β) n)) := by
  intro γ
  have hg : β ≤ γ := le_rfl
  have hγ := hβ.trans_le hg
  let b := ⌈sqrt n⌉₊
  have hb : sqrt n ≤ (b:ℝ) := Nat.le_ceil _
  let : NeZero (4*b) := ⟨(side_pos hn).ne'⟩
  have hs : (n:ℝ) ≤ (b:ℝ)^2 := by
    simpa only [Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ))] using
      pow_le_pow_left₀ (sqrt_nonneg _) hb 2
  obtain ⟨T,hT,hfit⟩ := time_choice hγ hx hl
  let w := (log n / log (log n))^γ
  have h1 : 0 < log (log n) := by linarith
  have hw : 1 ≤ w :=
    Real.one_le_rpow ((one_le_div h1).mpr (by linarith [log_le_sub_one_of_pos hx])) hγ.le
  have hf (ht : 0 < T) : growth w ^ (2^T : ℕ) ≤ (b:ℝ) := by
    refine le_trans ?_ hb
    rw [← Real.log_le_log_iff (by unfold growth; positivity) (by positivity),
      Real.log_pow,Real.log_sqrt (by positivity)]
    push_cast
    exact hfit ht
  obtain ⟨P⟩ := finiteTwo hs hw (by positivity) (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hγ)) hf
  have hh : (2:ℝ) / (2^γ)⁻¹ = (2:ℝ)*2^γ := by rw [div_inv_eq_mul]
  rw [← hh]
  refine ⟨{ X := P.X, cot := P.cot, f := P.f, lengths := ⟨P.lengths.far,?_⟩ }⟩
  intro x u
  refine (P.lengths.near x u).trans ?_
  simp only [Endpoint.edge,div_self (by norm_num : (2:ℝ) ≠ 0),sub_self,neg_zero,
    Real.rpow_zero,mul_one,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr
    (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hγ)).le)
  have hr := price_bound hβ hg hx hl hT
  change 202*(1/w + ((2:ℝ)^γ)⁻¹ ^ T) + 6/w ≤ _
  dsimp only at hr
  unfold w
  linarith [show 0 < 6/((log n/log (log n))^γ) by positivity]


end SharpMetricCotype.Book
