import SharpMetricCotype.Book.Depth
noncomputable section
open Finset Enflo Real
open scoped BigOperators
namespace SharpMetricCotype.Book
open Endpoint Lower Transport MeasureTheory

namespace Parameters
variable (P : Parameters)

namespace Size
variable {P} {x : ℝ} {n b K : ℕ} (h : P.Size x n b K)
include h

lemma xp : 0 < x := by linarith [h.large]
lemma x1 : 1 ≤ x := by linarith [h.large]
lemma np : 0 < (n:ℝ) := by linarith [h.hn]
lemma bp : 0 < (b:ℝ) := zero_lt_one.trans_le h.hb
lemma under {z a : ℝ} (hz : z ≤ P.m K+P.h+P.β+12) (ha : P.margin ≤ a) :
    x^z ≤ (b:ℝ)^a :=
  (Real.rpow_le_rpow_of_exponent_le h.x1 hz).trans
    (h.roof.trans (Real.rpow_le_rpow_of_exponent_le h.hb ha))

lemma below {z : ℝ} (hz : z ≤ P.m K+P.h+P.β+12) : x^z ≤ (b:ℝ) := by
  simpa using h.under hz ((min_le_left P.α (1-P.α)).trans P.asmall.le)

lemma clock : (K:ℝ) ≤ x := by
  have hh : (K:ℝ) ≤ P.B^K := by
    clear h
    induction K with
    | zero => simp
    | succ K ih =>
      have hk := one_le_pow₀ (n := K) P.big.le
      rw [Nat.cast_succ,pow_succ]
      nlinarith [P.two]
  exact hh.trans h.time

lemma high : (n:ℝ)^4 ≤ Real.exp (x^2*(1/2)) := by
  have := h.np
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_exp,← h.log]
  push_cast
  nlinarith [h.large]

lemma high' : (n:ℝ)^4 ≤ Real.exp (x^2) :=
  h.high.trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x]))

lemma mesh (i : Fin K) : 4 ≤ P.threshold x i*b := by
  have hx := h.xp
  have he := h.below (z := 1+P.u i) (by unfold u;linarith [P.mono i.isLt.le,P.bp])
  rw [Real.rpow_add hx,Real.rpow_one] at he
  rw [threshold,Real.rpow_neg hx.le]
  field_simp
  nlinarith [h.large,Real.rpow_pos_of_pos hx (P.u i)]

lemma small_mesh : 1/(n:ℝ) ≤ P.tolerance x*(1/b) := by
  have hx := h.xp
  have hb := h.bp
  have hn := h.np
  have he := h.below (z := 1+P.h) (by linarith [P.mp K,P.bp])
  rw [Real.rpow_add hx,Real.rpow_one] at he
  rw [tolerance,Real.rpow_neg hx.le]
  field_simp
  have hc : 4*x^P.h ≤ b := by nlinarith [Real.rpow_pos_of_pos hx P.h,h.large]
  nlinarith [h.ceil]

lemma enough_places (i : Fin K) : P.places x i ≤ n := by
  have hh := h.under (z := P.l i)
    (by linarith [P.up i,P.recurse i,P.mono (show i.val+1 ≤ K from i.isLt),P.hpos,P.bp])
    (le_refl P.margin)
  have h1 : P.margin * 2 ≤ 1 := by
    linarith [show P.margin ≤ P.α from min_le_left _ _,
      show P.margin ≤ 1-P.α from min_le_right _ _]
  have hx := h.xp
  apply le_trans _ h.le
  apply Nat.ceil_le.mpr
  refine (pow_le_pow_left₀ (by positivity) hh 2).trans ?_
  rw [← Real.rpow_mul_natCast h.bp.le]
  exact (Real.rpow_le_rpow_of_exponent_le h.hb
    (show P.margin * (↑(2:ℕ):ℝ) ≤ 1 by push_cast;exact h1)).trans_eq (Real.rpow_one _)

def schedule (h : P.Size x n b K) : Schedule n b K where
  L := x^2
  η := P.tolerance x
  M j := x^P.m j
  τ i := P.threshold x i
  r i := P.width x i
  s i := P.places x i
  npos := by linarith [h.hn]
  bpos := h.hb
  grid := h.grid
  ep := Real.rpow_pos_of_pos h.xp _
  es := Real.rpow_le_one_of_one_le_of_nonpos h.x1 (neg_nonpos.mpr P.hpos.le)
  mp j := Real.one_le_rpow h.x1 (P.mp j)
  mono _ hi := Real.rpow_le_rpow_of_exponent_le h.x1 (P.mono hi)
  mesh := h.mesh
  tol i := by
    rw [threshold,tolerance,← Real.rpow_add h.xp,u]
    exact le_of_eq (by congr 1;ring)
  smooth i := P.smooth h.large i
  setup := by
    have hn := h.hn
    have hx := h.xp
    have he : Fintype.card (Square.Idx n) = n*2 := by simp [Square.Idx]
    refine ⟨by rw [he];push_cast;linarith,
      by rw [Fintype.card_fin];nlinarith [h.clock,h.large],
      by nlinarith [h.large],?_,by linarith,
      ⟨Real.rpow_pos_of_pos hx _,Real.rpow_le_one_of_one_le_of_nonpos h.x1
        (neg_nonpos.mpr P.hpos.le)⟩,
      ⟨one_div_pos.mpr h.bp,(div_le_one h.bp).mpr h.hb⟩,h.small_mesh,?_,?_,?_,?_⟩
    · refine le_trans ?_ h.high'
      nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ (n:ℝ)) (show 2 ≤ 4 by decide)]
    · intro i
      rw [he]
      exact ⟨by exact_mod_cast (P.slots h.x1 i).1,(h.enough_places i).trans (by omega)⟩
    · exact fun i => ⟨Real.rpow_pos_of_pos hx _,Real.rpow_le_one_of_one_le_of_nonpos h.x1
        (neg_nonpos.mpr (P.up i).le)⟩
    · intro i
      have hw : 1 ≤ P.width x i := Real.one_le_rpow h.x1 (P.vp i).le
      linarith
    exact fun i => P.width_ok h.large i
end Size
end Parameters
end SharpMetricCotype.Book
