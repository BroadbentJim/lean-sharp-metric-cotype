import SharpMetricCotype.Book.Fit
import SharpMetricCotype.Combination.Common
noncomputable section
open Finset Enflo Real
open scoped BigOperators
namespace SharpMetricCotype.Book
open Endpoint Lower Transport MeasureTheory

namespace Parameters
variable {q β : ℝ}

def ofExponents (hq : 2 < q) (hβ : 0 < β) : Parameters := by
  let α := 1-2/q
  have hp : 0 < q := by linarith
  have hα : 0 < α := sub_pos.mpr ((div_lt_one hp).mpr hq)
  have hα' : 0 < 1-α := by unfold α; rw [sub_sub_cancel]; positivity
  refine ⟨α,β,q/2+2,max ((β+1)/α) ((β+1)/(1-α)),hα,by linarith,hβ,?_,?_,?_⟩
  · unfold α
    rw [sub_sub_cancel]
    field_simp
    ring
  · exact (div_le_iff₀ hα).mp (le_max_left _ _)
  exact (div_le_iff₀ hα').mp (le_max_right _ _)

variable (P : Parameters)
def price := Model.factorCost P.α P.ρ * 4^P.α * (P.R*P.B)^P.β
lemma fcpos (hq : 2 < q) (ha : P.α = 1-2/q) : 0 < Model.factorCost P.α P.ρ := by
  have hp := P.ap
  have hs : 0 < scale P.α := ha.symm ▸ scale_pos hq
  have hr := sub_pos.mpr P.rs
  unfold Model.factorCost Model.earlyCost
  positivity
lemma price_pos (hq : 2 < q) (ha : P.α = 1-2/q) : 0 < P.price := by
  have h := P.fcpos hq ha
  have := P.Bp
  have := zero_lt_one.trans_le P.Rbig
  unfold price
  positivity

theorem finite (hq : 2 < q) (ha : P.α = 1-2/q) {n K : ℕ} (hn : 0 < n)
    (h : P.Size (log n) n ⌈sqrt n⌉₊ K) :
    Nonempty (Piece n (side n) q (cotypePrice P.α P.ρ) (edge q P.price (rateTwo P.β n) n)) := by
  let b := ⌈sqrt n⌉₊
  let : NeZero (4*b) := ⟨(side_pos hn).ne'⟩
  have hh := h.schedule.construct hq P.rp P.rs h.kp (by rw [← ha];exact h.fits)
  dsimp only at hh
  rw [← ha] at hh
  obtain ⟨W⟩ := hh
  refine ⟨{X := W.X, cot := W.cot, f := W.f, lengths := ⟨W.lengths.far,?_⟩}⟩
  intro x u
  have hb : 0 < (b:ℝ) := h.bp
  have hp := P.fcpos hq ha
  refine (W.lengths.near x u).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h.rate (by positivity : 0 ≤ (1/(b:ℝ))^P.α)) hp.le).trans_eq ?_)
  change _ = P.price * ((↑(4*b : ℕ):ℝ)^(-(1-2/q))) * rateTwo P.β n
  rw [← ha,Nat.cast_mul,Nat.cast_ofNat,Real.rpow_neg (by positivity),
    Real.mul_rpow (by norm_num) hb.le,one_div,Real.inv_rpow hb.le,price,rateTwo]
  field_simp

theorem global_result (hq : 2 < q) (ha : P.α = 1-2/q) :
    ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, 0 < N ∧
      EndpointConclusion q (2^(1+P.α)*P.B^P.β) D (rateTwo P.β) N := by
  have h : 2^(1+P.α)*P.B^P.β = cotypePrice P.α P.ρ := by
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_one,cotypePrice,ρ,div_inv_eq_mul]
  rw [h]
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_gt_atTop (0:ℕ)).and P.eventually_size)
  have hn := (hN N le_rfl).1
  have hc := P.rp
  refine ⟨P.price,P.price_pos hq ha,N,hn,endpoint_of_finite hq.le
    (by unfold cotypePrice;positivity) (P.price_pos hq ha) hn ?_ ?_⟩
  · intro n h
    obtain ⟨K,hK⟩ := (hN n h).2
    have h0 : 1 < log n := by linarith [hK.large]
    have := Real.log_pos h0
    have := hK.xp
    unfold rateTwo;positivity
  intro n h
  obtain ⟨hn,_,hK⟩ := hN n h
  exact P.finite hq ha hn hK

end Parameters

end SharpMetricCotype.Book
