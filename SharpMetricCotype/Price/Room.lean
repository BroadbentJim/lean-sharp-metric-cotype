import SharpMetricCotype.Price.Design

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Endpoint Lower Book Real
namespace Design

structure Size (P : Design) (x : ℝ) (n b K : ℕ) : Prop where
  hn : 4 ≤ (n:ℝ)
  hb : 1 ≤ (b:ℝ)
  grid : (n:ℝ) ≤ (b:ℝ)^2
  ceil : (b:ℝ) ≤ 2*(n:ℝ)^(1/2+P.δ K)
  root : x = (n:ℝ)^P.a K
  large : 1000 ≤ x
  clock : (K:ℝ) ≤ x
  high' : (n:ℝ)^4 ≤ Real.exp (x^2)


namespace Size
variable {P : Design} {x L : ℝ} {n b K : ℕ} (h : P.Size x n b K)
include h

lemma xp : 0 < x := by linarith [h.large]
lemma x1 : 1 ≤ x := by linarith [h.large]
lemma np : 0 < (n:ℝ) := by linarith [h.hn]
lemma n1 : 1 ≤ (n:ℝ) := by linarith [h.hn]
lemma bp : 0 < (b:ℝ) := zero_lt_one.trans_le h.hb

lemma small_mesh : 1/(n:ℝ) ≤ P.tolerance x*(1/b) := by
  have hx := h.xp
  have hn := h.np
  have hb := h.bp
  rw [tolerance,Real.rpow_neg hx.le]
  field_simp
  rw [mul_comm _ (b:ℝ)]
  have h2 : 2 ≤ x := by linarith [h.large]
  refine le_trans (mul_le_mul_of_nonneg_right (h.ceil.trans
    (mul_le_mul_of_nonneg_right h2 (by positivity))) (by positivity : 0 ≤ x^(6:ℝ))) ?_
  rw [h.root,← Real.rpow_mul hn.le,← Real.rpow_add hn,← Real.rpow_add hn]
  exact (Real.rpow_le_rpow_of_exponent_le h.n1
    (by linarith [P.asmall' K,P.dsmall K,P.asmall] : P.a K + (1/2+P.δ K) + P.a K * 6 ≤ 1)).trans_eq
      (Real.rpow_one _)

lemma enough_places (i : Fin K) : P.places x i ≤ n := by
  apply Nat.ceil_le.mpr
  rw [h.root,← Real.rpow_mul h.np.le,← Real.rpow_mul_natCast h.np.le]
  refine (Real.rpow_le_rpow_of_exponent_le h.n1 ?_).trans_eq (Real.rpow_one _)
  push_cast
  linarith [mul_le_mul_of_nonneg_left
    (by linarith [P.recurse i,P.mono (show i.val+1 ≤ K from i.isLt)] : P.l i ≤ P.m K)
    (P.pos K).le,P.roof K,P.r1]

def schedule (h : P.Size x n b K) : Agenda n b K where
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
  es := Real.rpow_le_one_of_one_le_of_nonpos h.x1 (neg_nonpos.mpr (by norm_num : (0:ℝ) ≤ 6))
  mp j := Real.one_le_rpow h.x1 (P.mp j)
  mono _ hi := Real.rpow_le_rpow_of_exponent_le h.x1 (P.mono hi)
  setup := by
    have hn := h.hn
    have hx := h.xp
    have he : Fintype.card (Square.Idx n) = n*2 := by simp [Square.Idx]
    refine ⟨by rw [he];push_cast;linarith,
      by rw [Fintype.card_fin];nlinarith [h.clock,h.large],
      by nlinarith [h.large],?_,by linarith,
      ⟨Real.rpow_pos_of_pos hx _,Real.rpow_le_one_of_one_le_of_nonpos h.x1
        (neg_nonpos.mpr (by norm_num : (0:ℝ) ≤ 6))⟩,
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


lemma ready (hl : 2 < L) (hc : 2*L^K ≤ x) (hf : 2*Grids.factor L ≤ x) :
    h.schedule.Ready L := by
  have hx := h.xp
  have h1 := h.x1
  have hp : 1 ≤ L := by linarith
  have hm (i : Fin K) : x*x^P.l i ≤ x^P.m (i.val+1) := by
    nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx]
    exact Real.rpow_le_rpow_of_exponent_le h1 (P.recurse i)
  constructor
  · intro i
    change L^i.val*L*Real.sqrt (P.places x i) ≤ x^P.m (i.val+1)
    rw [← pow_succ]
    refine (mul_le_mul_of_nonneg_left (P.slots h1 i).2 (by positivity : 0 ≤ L^(i.val+1))).trans ?_
    rw [← mul_assoc,mul_comm _ (2:ℝ)]
    exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hp (show i.val+1 ≤ K from i.isLt)) (by norm_num : (0:ℝ) ≤ 2)).trans hc)
      (by positivity)).trans (hm i)
  · intro i
    change 2/P.threshold x i ≤ x^P.m (i.val+1)
    rw [threshold,Real.rpow_neg hx.le,div_inv_eq_mul]
    exact (mul_le_mul (by linarith [h.large] : 2 ≤ x)
      (Real.rpow_le_rpow_of_exponent_le h1 (by unfold l;linarith [P.vp i,P.up i] : P.u i ≤ P.l i))
      (by positivity) hx.le).trans (hm i)
  intro i
  change x^P.m i*(2*Grids.factor L*P.threshold x i) ≤ P.tolerance x
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf
    (Real.rpow_pos_of_pos hx _).le) (by positivity : 0 ≤ x^P.m i)) ?_
  rw [threshold,tolerance,← mul_assoc,mul_comm _ x]
  rw [mul_assoc,← Real.rpow_add hx,u,show P.m i + -(P.m i + 12) = -12 by ring]
  nth_rw 1 [← Real.rpow_one x]
  rw [← Real.rpow_add hx]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

end Size
end Design

end SharpMetricCotype.Price
