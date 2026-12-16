import SharpMetricCotype.Price.Enough
import SharpMetricCotype.Price.Witness

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Endpoint Lower Filter Topology Real

def design {q : ℝ} (hq : 2 < q) : Design where
  α := 1-2/q
  ap := sub_pos.mpr ((div_lt_one (by linarith : 0 < q)).mpr hq)
  asmall := sub_lt_self _ (div_pos (by norm_num) (by linarith))

variable {q C l L δ : ℝ} {K : ℕ}

lemma design_rho (hq : 2 < q) : (design hq).rho = 2/q := by
  unfold Design.rho design
  simp

lemma design_base (hq : 2 < q) : (design hq).B = 1+q/2 := by
  rw [Design.B,design_rho,one_div,inv_div]

theorem higher_piece (hq : 2 < q) (hc : liftCost < C) (hk : 0 < K) (hL : 2 < L) :
    ∀ᶠ n : ℕ in atTop, ∃ (b : ℕ) (_ : NeZero b),
      (n:ℝ)^(1/2+(design hq).δ K) ≤ b ∧
      Nonempty (FinitePiece n (4*b) q C
        (edgeCost q ((design hq).target K (liftCost/C) L) n b)) := by
  let P := design hq
  have hc' := liftCost_pos.trans hc
  have hl := div_pos liftCost_pos hc'
  have hu := (div_lt_one hc').mpr hc
  have hx := (tendsto_rpow_atTop (P.pos K)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4,hx.eventually (P.eventually K hl hu hL hc)]
    with n hn hh
  let x := (n:ℝ)^P.a K
  let b := ⌈(n:ℝ)^(1/2+P.δ K)⌉₊
  obtain ⟨h1,hk',hh,he,hg,hf,hs⟩ := hh
  have H : P.Size x n b K := P.room (by exact_mod_cast hn) rfl h1 hk' hh
  let _ : NeZero b := ⟨(Nat.cast_pos.mp H.bp).ne'⟩
  refine ⟨b,inferInstance,Nat.le_ceil _,H.schedule.piece hL (H.ready hL he hg) hq hl hu
    hc'.le (by field_simp) H.wp (P.payment hL H.xp hf) hk ?_⟩
  have hb := H.bill hl hu hL
  change P.extra K (liftCost/C)*x^(-P.margin) ≤ P.spare K (liftCost/C) L at hs
  rw [Design.spare,le_sub_iff_add_le] at hs
  refine (hb.trans (mul_le_mul_of_nonneg_right hs H.unit_p.le)).trans_eq ?_
  rw [Design.unit,show P.rho/2 = 1/q by unfold P; rw [design_rho]; ring,edgeCost,mul_div_assoc]

theorem scales_higher (hq : 2 < q) (hc : liftCost < C) (hk : 0 < K) (hL : 2 < L)
    (hd : δ < (design hq).δ K) :
    allScales q C δ ((design hq).target K (liftCost/C) L) := by
  intro A _
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hd)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n,hn,ha,b,hb,hh,h⟩ := ((eventually_gt_atTop 0).and
    ((ht.eventually (eventually_ge_atTop A)).and (higher_piece hq hc hk hL))).exists
  refine ⟨n,b,hb,hn,le_trans (mul_le_mul_of_nonneg_right ha (by positivity)) ?_,h⟩
  change (n:ℝ)^((design hq).δ K-δ)*(n:ℝ)^(1/2+δ) ≤ _
  rw [← Real.rpow_add (by positivity),show (design hq).δ K-δ+(1/2+δ) =
    1/2+(design hq).δ K by ring]
  exact hh

end SharpMetricCotype.Price
