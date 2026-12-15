import SharpMetricCotype.Book.Lengths
import SharpMetricCotype.Cyclic
noncomputable section
open Finset Enflo Real
open scoped BigOperators
namespace SharpMetricCotype.Book
open Endpoint Lower Transport MeasureTheory

variable {X Ω Z W J : Type} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
namespace Model
variable {B : Model X Ω Z W J} {P Q : Field X Ω Z} {u u' a a' m : ℝ} {j : ℕ}

variable {α q r : ℝ} {A : J → ℝ}
structure Fits (B : Model X Ω Z W J) (A : J → ℝ) (α r : ℝ) : Prop where
  err : 4*B.η * ((B.η⁻¹)^α) * liftCost ≤ (1-r)/4 * r^B.K
  read : B.M B.K * B.Δ ≤ B.Δ^α*r^B.K
  tail : (1/B.U)^α ≤ B.Δ^α*r^B.K
  small : B.η^α ≤ r^B.K
  count : (Fintype.card J : ℝ)*B.η ≤ r^B.K
  pay : ∀ i, A i ^ (1-α) * B.D i ^ α ≤ B.η

def earlyCost (α : ℝ) := 1/α + (3+2^(1-α))*scale α

omit [DecidableEq J] in
lemma cost_bound (h : B.Fits A α r) (hr : 0 < r)
    (hα : 0 < α) (hs : 0 < scale α) (j : ℕ) :
    B.capSum A α j ≤ earlyCost α * (B.Δ^α*r^B.K) +
      (if j < B.K then 0 else 2*scale α * B.Δ^α) := by
  have hd := B.dp
  have hp := zero_lt_one.trans_le B.up
  have he : (2:ℝ)^(1-α) * 2^α = 2 := by rw [← Real.rpow_add (by norm_num),sub_add_cancel,Real.rpow_one]
  have ht : (2:ℝ)^(1-α)*(2/B.U)^α * scale α ≤ 2*scale α*(B.Δ^α*r^B.K) := by
    rw [show 2/B.U = 2*(1/B.U) by ring, Real.mul_rpow (by norm_num) (by positivity),
      ← mul_assoc,he,mul_right_comm]
    exact mul_le_mul_of_nonneg_left h.tail (by positivity)
  have hm : ∑ i, A i ^ (1-α) * (B.Δ * B.D i)^α * scale α ≤
      scale α * (B.Δ^α*r^B.K) := by
    calc
      _ ≤ ∑ _i : J, scale α * B.Δ^α * B.η := by
        refine sum_le_sum fun i _ => ?_
        rw [Real.mul_rpow hd.le (B.Dp _).le]
        exact le_trans (le_of_eq (by ring))
          (mul_le_mul_of_nonneg_left (h.pay i) (by positivity : 0 ≤ scale α * B.Δ^α))
      _ ≤ _ := by
        rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm,mul_assoc (scale α)]
        exact le_trans (le_of_eq (by ring))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.count
            (by positivity : 0 ≤ B.Δ^α)) hs.le)
  have h0 := mul_le_mul_of_nonneg_left h.read (by positivity : 0 ≤ 1/α)
  unfold capSum earlyCost tag
  split
  · rw [Real.mul_rpow hd.le B.ep.le]
    have hz := mul_le_mul_of_nonneg_left h.small
      (by positivity : 0 ≤ 2^(1-α)*B.Δ^α*scale α)
    linarith only [ht,hm,h0,hz]
  rw [Real.mul_rpow hd.le (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [ht,hm,h0,congrArg (fun a => a*scale α*B.Δ^α) he,
    show 0 ≤ 2^(1-α)*scale α*B.Δ^α*r^B.K by positivity]

lemma tail_series {K T : ℕ} (hr : 0 < r) (hr' : r < 1) (hK : K ≤ T)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {f : ℕ → ℝ}
    (h : ∀ j, f j ≤ a + if j < K then 0 else b) :
    series r T f ≤ 1/(1-r) * (a+r^K*b) := by
  refine (sum_le_sum (s := range (T+1)) fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (pow_nonneg hr.le i)).trans ?_
  simp only [mul_add,sum_add_distrib,← sum_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right (geom hr hr' _) ha) ?_
  rw [show T+1 = K+(T+1-K) by omega,sum_range_add]
  have hz : ∑ i ∈ range K, r^i*(if i < K then 0 else b) = 0 :=
    sum_eq_zero fun i hi => by rw [ite_eq_left (mem_range.mp hi),mul_zero]
  rw [hz,zero_add]
  simp only [not_lt.mpr (Nat.le_add_right K _), ite_false,pow_add,mul_assoc,← mul_sum,← sum_mul]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (geom hr hr' (T+1-K)) (by positivity : 0 ≤ r^K*b))

def factorCost (α r : ℝ) := 4*α * (20/α + 1/(1-r)*(earlyCost α + 2*scale α))

open Filter
theorem piece {n m : ℕ} [NeZero m] {B : Model (Torus n m) Ω Z (Fin n → Option Bool) J}
    (hq : 2 < q) (hr : 0 < r) (hr' : r < 1) (hc : B.CanSmooth)
    (ht : B.Translates A) (ha : ∀ i, 0 < A i) (hm : ∀ i ≤ B.K, B.M i ≤ B.M B.K)
    (he : ∀ x v, B.next x v = x+ternary m v)
    (hf : ∀ x j, ∃ f, ((B.tower 0).test 1).ok f ∧ 1/4 ≤ f x - f (x+axis m j))
    (fits : B.Fits A (1-2/q) r) :
    let α := 1-2/q
    Nonempty (Piece n m q (cotypePrice α r) (factorCost α r * (B.Δ^α*r^B.K))) := by
  intro α
  have hα : 0 < α := sub_pos.mpr ((div_lt_one (by linarith : 0 < q)).mpr hq)
  have hα' : α < 1 := sub_lt_self _ (div_pos (by norm_num) (by linarith))
  have hd := B.dp
  have hs : 0 < scale α := scale_pos hq
  obtain ⟨T,hK,hT⟩ := ((eventually_ge_atTop B.K).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').eventually
      (gt_mem_nhds (show 0 < B.Δ^α*r^B.K by positivity)))).exists
  let N := fun i => (B.tower i).level α
  let w := 10*r^T/α
  have hw : 0 < w := by unfold w;positivity
  have hh := Profile.seminorms B.tower hα
  refine build_piece (T := T) N hh hw hr (4*α) (by positivity)
    (fun _ => budget _ hq hr hr' B.ep hK fits.err
      (fun _ hj _ hu => first hc hj hu)
      (fun i hi => by simp [tower,min_eq_right hi]) (fun _ => B.last)) ?_ ?_
  · intro x j
    let ν := delta (x+axis m j) - delta x
    have h : 1/α * (1/4) ≤ N 0 ν := Profile.far hα (hf x j)
    have h0 := one_level hr.le (Nat.zero_le T) (fun j => hh.nn j ν)
    rw [pow_zero,one_mul] at h0
    rw [show (1:ℝ) = 4*α*(1/α*(1/4)) by field_simp]
    exact mul_le_mul_of_nonneg_left ((h.trans h0).trans
      (le_add_of_nonneg_left (mul_nonneg hw.le (tv_nn _)))) (by positivity)
  intro x v
  let ν := delta (B.next x v) - delta x
  rw [← he]
  have h0 : w * tv ν ≤ 20/α * (B.Δ^α*r^B.K) := by
    refine (mul_le_mul_of_nonneg_left (tv_delta _ _) hw.le).trans ?_
    unfold w
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hT.le
      (by positivity : 0 ≤ 20/α))
  have h1 := tail_series hr hr' hK (a := earlyCost α * (B.Δ^α*r^B.K))
    (b := 2*scale α*B.Δ^α) (by unfold earlyCost;positivity) (by positivity)
    (fun j => (length_le ht ha hm hα hα' x v j).trans (cost_bound fits hr hα hs j))
  exact (mul_le_mul_of_nonneg_left (add_le_add h0 h1) (by positivity : 0 ≤ 4*α)).trans_eq
    (by unfold factorCost;ring)

end Model

end SharpMetricCotype.Book
