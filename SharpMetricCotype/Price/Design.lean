import SharpMetricCotype.Price.Aggregate

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Endpoint Lower
structure Design where
  α : ℝ
  ap : 0 < α
  asmall : α < 1

namespace Design
variable (P : Design)
def rho := 1-P.α
def B := 1+1/P.rho
def m (j : ℕ) := (18*P.rho+30)*(P.B^j-1)
def u (j : ℕ) := P.m j + 12
def v (j : ℕ) := (P.α*(P.u j+4)+6)/P.rho
def l (j : ℕ) := P.v j + 2*P.u j + 17
def margin := min P.α P.rho
def a (K : ℕ) := P.rho/(192*P.B^K)
def δ (K : ℕ) := P.margin/(128*P.B^K)
lemma a1 : 0 < P.rho := sub_pos.mpr P.asmall
lemma r1 : P.rho < 1 := sub_lt_self _ P.ap
lemma big : 1 < P.B := lt_add_of_pos_right _ (one_div_pos.mpr P.a1)
lemma bp : 0 < P.B := zero_lt_one.trans P.big
lemma margin_pos : 0 < P.margin := lt_min P.ap P.a1
lemma pos (K) : 0 < P.a K := div_pos P.a1 (mul_pos (by norm_num) (pow_pos P.bp _))
lemma dp (K) : 0 < P.δ K := div_pos P.margin_pos (mul_pos (by norm_num) (pow_pos P.bp _))
lemma cp : 0 < 18*P.rho+30 := by linarith [P.a1]
lemma mp (j : ℕ) : 0 ≤ P.m j :=
  mul_nonneg P.cp.le (sub_nonneg.mpr (one_le_pow₀ P.big.le))
lemma mono {i j : ℕ} (h : i ≤ j) : P.m i ≤ P.m j :=
  mul_le_mul_of_nonneg_left (sub_le_sub (pow_le_pow_right₀ P.big.le h) (le_refl 1)) P.cp.le

lemma up (j : ℕ) : 0 < P.u j := by unfold u;linarith [P.mp j]
lemma vp (j : ℕ) : 0 < P.v j := by
  have := P.up j; have := P.ap; have := P.a1;unfold v;positivity
lemma lp (j : ℕ) : 0 < P.l j := by
  have := P.up j; have := P.vp j; unfold l;positivity
lemma recurse (j : ℕ) : 1+P.l j ≤ P.m (j+1) := by
  have he : P.m (j+1) = P.B*P.m j + (18*P.rho+30)/P.rho := by
    rw [m,m,pow_succ,B];ring
  rw [he,l,v,u,B]
  have := P.a1
  rw [show P.α = 1-P.rho by unfold rho;ring]
  field_simp
  linarith [P.r1]

lemma roof (K) : P.a K*P.m K ≤ P.rho/4 := by
  have h := P.a1
  have hb := P.bp
  rw [a,m,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<4)]
  have h1 := one_le_pow₀ (n:=K) P.big.le
  have h2 := mul_le_mul_of_nonneg_right (by linarith [P.r1] : 18*P.rho+30 ≤ 48)
    (sub_nonneg.mpr h1)
  linarith only [mul_le_mul_of_nonneg_left h2 h.le,h]

lemma asmall' (K) : P.a K ≤ 1/192 := by
  rw [a,div_le_div_iff₀ (by have := P.bp;positivity) (by norm_num : (0:ℝ) < 192)]
  linarith [P.r1,one_le_pow₀ (n:=K) P.big.le]
lemma dsmall (K) : P.δ K ≤ P.α/128 := by
  rw [δ,div_le_div_iff₀ (by have := P.bp;positivity) (by norm_num : (0:ℝ)<128)]
  linarith [show P.margin ≤ P.α from min_le_left _ _,
    le_mul_of_one_le_right P.ap.le (one_le_pow₀ (n:=K) P.big.le)]
lemma link (K) : P.δ K * P.rho ≤ P.a K*(2*P.margin) := by
  have := P.bp
  have := P.a1
  have := P.margin_pos
  rw [δ,a]
  field_simp
  norm_num

variable {x : ℝ}
def threshold (x : ℝ) (i : ℕ) := x ^ (-P.u i)
def places (x : ℝ) (i : ℕ) := ⌈(x^P.l i)^2⌉₊
def width (x : ℝ) (i : ℕ) := x ^ P.v i
def tolerance (_P : Design) (x : ℝ) := x ^ (-(6:ℝ))

lemma slots (hx : 1 ≤ x) (i : ℕ) :
    1 ≤ (P.places x i:ℝ) ∧ Real.sqrt (P.places x i) ≤ 2*x^(P.l i) := by
  have h := Real.one_le_rpow hx (P.lp i).le
  refine ⟨(one_le_pow₀ h).trans (Nat.le_ceil _),?_⟩
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  exact (Nat.ceil_lt_add_one (sq_nonneg (x^P.l i))).le.trans (by nlinarith)

lemma width_ok (hx : 1000 ≤ x) (i : ℕ) :
    (x^2)^5*(2*P.width x i)/(P.tolerance x*(P.threshold x i)^2) ≤
      Real.sqrt (P.places x i) := by
  have hp : 0 < x := by linarith
  have hs : x^P.l i ≤ Real.sqrt (P.places x i) :=
    Real.le_sqrt_of_sq_le (Nat.le_ceil _)
  refine le_trans ?_ hs
  have hw : 0 < P.width x i := Real.rpow_pos_of_pos hp _
  have he : 0 < P.tolerance x := Real.rpow_pos_of_pos hp _
  refine le_trans (b := (x^2)^5*(x*P.width x i)/(P.tolerance x*(P.threshold x i)^2))
    (by gcongr;linarith) ?_
  rw [width,tolerance,threshold,← pow_mul,← Real.rpow_natCast,
    ← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
  rw [show x*x^P.v i = x^(1+P.v i) by rw [Real.rpow_add hp,Real.rpow_one],
    ← Real.rpow_add hp,← Real.rpow_sub hp,l]
  push_cast
  exact le_of_eq (by congr 1;ring)


lemma pay (hx : 0 < x) (i : ℕ) :
    (1/P.width x i)^(1-P.α) * (x^4/P.threshold x i)^P.α = P.tolerance x := by
  rw [width,threshold,tolerance,one_div,← Real.rpow_neg hx.le,
    ← Real.rpow_mul hx.le,← Real.rpow_natCast,
    ← Real.rpow_sub hx,← Real.rpow_mul hx.le,← Real.rpow_add hx]
  congr 1
  have h : 0 < 1-P.α := P.a1
  unfold v rho
  push_cast
  field_simp
  ring


end Design

end SharpMetricCotype.Price
