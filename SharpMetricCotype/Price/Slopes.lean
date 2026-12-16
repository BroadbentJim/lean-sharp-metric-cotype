import SharpMetricCotype.Price.HigherPiece
import SharpMetricCotype.Price.Exponent

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Endpoint Lower Filter Topology Real
variable {q C δ : ℝ} {K : ℕ}

def ratio (C : ℝ) := C/(2*liftCost)
def slope (C : ℝ) (K : ℕ) := 2*(1+(ratio C-1)/(K+1:ℝ))

lemma ratio_pos (hc : 2*liftCost < C) : 1 < ratio C :=
  (one_lt_div (mul_pos (by norm_num) liftCost_pos)).mpr hc

lemma slope_gt (hc : 2*liftCost < C) (K : ℕ) : 2 < slope C K := by
  unfold slope
  linarith [div_pos (sub_pos.mpr (ratio_pos hc)) (by positivity : 0 < (K+1:ℝ))]

lemma slope_bound (hc : 2*liftCost < C) (K : ℕ) :
    slope C K ^ K ≤ 2^K * exp (ratio C-1) := by
  have hd := sub_pos.mpr (ratio_pos hc)
  rw [slope,mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have he := Real.add_one_le_exp ((ratio C-1)/(K+1:ℝ))
  rw [add_comm] at he
  refine (pow_le_pow_left₀ (by positivity) he K).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

open NormedSpace in
theorem higher_witness (hq : 2 < q) (hc : 2*liftCost < C) :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
      (_ : TopologicalSpace.SeparableSpace Y),
      Function.Surjective (inclusionInDoubleDual ℝ Y) ∧ First Y q C ∧
      ∀ K : ℕ, 0 < K → ∀ᶠ n : ℕ in atTop, ∃ b : ℕ, 0 < b ∧
        (n:ℝ)^(1/2+(design hq).δ K) ≤ b ∧
        ∀ (M : ℕ) [NeZero M], 2 ∣ M →
          ∃ g : Torus n M → Y, rejects q ((design hq).target K (liftCost/C) (slope C K)) b g := by
  classical
  have h := liftCost_pos
  have hC : 0 < C := by linarith
  let D := fun K => (design hq).target K (liftCost/C) (slope C K)
  let I := {i : ℕ × ℕ × ℕ // 0 < i.1 ∧ 0 < i.2.2 ∧ ∃ _ : NeZero i.2.2,
    Nonempty (FinitePiece i.1 (4*i.2.2) q C (edgeCost q (D i.2.1) i.1 i.2.2))}
  let b := fun i : I => i.val.2.2
  let _ : ∀ i, NeZero (b i) := fun i => ⟨i.property.2.1.ne'⟩
  have hd (k : ℕ) : 0 ≤ D k := by
    have := (design hq).a1
    have := sub_pos.mpr ((div_lt_one hC).mpr (by linarith : liftCost < C))
    have := slope_gt hc k
    unfold D Design.target
    positivity
  obtain ⟨Y,g,m,a,s,hr,ht,hw⟩ := assemble_finite hq.le hC.le (fun i : I => i.val.1)
    b (fun i => D i.val.2.1) (fun i => i.property.1) (fun i => hd _) (fun i =>
      i.property.2.2.choose_spec)
  refine ⟨Y,g,m,a,s,hr,ht,fun K hk => ?_⟩
  filter_upwards [eventually_gt_atTop 0,higher_piece hq (by linarith : liftCost < C)
    hk (slope_gt hc K)] with n hn hb
  obtain ⟨b,hb,hh,hp⟩ := hb
  exact ⟨b,NeZero.pos b,hh,(hw ⟨(n,K,b),hn,NeZero.pos b,hb,hp⟩).2⟩

lemma higher_C (hc : 2*liftCost < C) : 1 ≤ C := by
  have : 1 ≤ liftCost := Real.one_le_exp (by norm_num)
  linarith

lemma some_feasible (hq : 2 < q) (hc : 1 ≤ C) (hd : 0 < δ) :
    ∃ Γ, Feasible q C δ Γ := by
  have ht := sum_le_sum (s:=range (depth δ)) (f:=fun _ => (1:ℝ))
    (g:=fun i => (q/2)^(i+1)) fun _ _ => one_le_pow₀ (by linarith)
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at ht
  have hh := (depth_ok hd)
  rw [show growth 2 (depth δ) = depth δ by simp [growth]] at hh
  exact ⟨_,feasible_upper hq.le hc hd (depth_pos hd)
    (hh.trans (mul_le_mul_of_nonneg_left ht (by positivity)))⟩

def prefactor (q C : ℝ) := (1-liftCost/C)*(2/q)*exp (-(ratio C-1))/32

lemma higher_comparison (hq : 2 < q) (hc : 2*liftCost < C) (K : ℕ) :
    let D := (design hq).target K (liftCost/C) (slope C K)
    0 < D ∧ prefactor q C * ratio C^K ≤ 1/(4*D) := by
  have he := liftCost_pos
  have hC : 0 < C := by linarith
  have hL := slope_gt hc K
  have hu := sub_pos.mpr ((div_lt_one hC).mpr (by linarith : liftCost < C))
  have hr := (design hq).a1
  have ht : 0 < (design hq).target K (liftCost/C) (slope C K) := by
    unfold Design.target
    positivity
  refine ⟨ht,?_⟩
  have hp := slope_bound hc K
  rw [Design.target,design_rho,prefactor,Real.exp_neg,ratio,div_pow,mul_pow,mul_pow,div_pow]
  have ep := Real.exp_pos (ratio C-1)
  unfold ratio at hp ep
  field_simp at hp ⊢
  linarith only [mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ C-liftCost)]


theorem higher_finite (hq : 2 < q) (hc : 2*liftCost < C) (hd : 0 < δ) (hk : 0 < K)
    (hs : δ < (design hq).δ K) :
    prefactor q C * ratio C^K ≤ price q C δ := by
  obtain ⟨_,hf⟩ := some_feasible hq (higher_C hc) hd
  have h := higher_comparison hq hc K
  have he : liftCost < C := by linarith [liftCost_pos]
  exact h.2.trans (lower_price hq.le h.1 (scales_higher hq he hk (slope_gt hc K) hs) hf)

end SharpMetricCotype.Price
