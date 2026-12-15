import SharpMetricCotype.Book.Construction
noncomputable section
open Finset Enflo Real
open scoped BigOperators
namespace SharpMetricCotype.Book
open Endpoint Lower Transport MeasureTheory

structure Parameters where
  α : ℝ
  β : ℝ
  B : ℝ
  h : ℝ
  ap : 0 < α
  asmall : α < 1
  bp : 0 < β
  base : B = 3 + α/(1-α)
  small : β+1 ≤ h*α
  absorb : β+1 ≤ h*(1-α)

namespace Parameters
variable (P : Parameters)

def C := (P.α*(P.h+4)+P.h)/(1-P.α) + 4*P.h+12
def m (j : ℕ) := P.C * (P.B^j-1)
def u (j : ℕ) := P.m j + P.h
def v (j : ℕ) := (P.α*(P.u j+4)+P.h)/(1-P.α)
def l (j : ℕ) := 1+P.v j + 2*P.u j + P.h+10
def ρ := (P.B^P.β)⁻¹
def margin := min P.α (1-P.α)
def R := 2*(P.C + P.h+P.β+12)/P.margin

lemma a1 : 0 < 1-P.α := sub_pos.mpr P.asmall
lemma two : 2 ≤ P.B := by
  rw [P.base];linarith [div_pos P.ap P.a1]
lemma big : 1 < P.B := by linarith [P.two]
lemma Bp : 0 < P.B := zero_lt_one.trans P.big
lemma rp : 0 < P.ρ := inv_pos.mpr (Real.rpow_pos_of_pos P.Bp _)
lemma rs : P.ρ < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow P.big P.bp)
lemma hp : P.β+1 ≤ P.h := by linarith [P.small,P.absorb,P.bp]
lemma hpos : 0 < P.h := by linarith [P.hp,P.bp]
lemma cp : 0 < P.C := by have := P.hpos; have := P.ap; have := P.a1; unfold C;positivity
lemma mp (j : ℕ) : 0 ≤ P.m j :=
  mul_nonneg P.cp.le (sub_nonneg.mpr (one_le_pow₀ P.big.le))
lemma mono {i j : ℕ} (h : i ≤ j) : P.m i ≤ P.m j :=
  mul_le_mul_of_nonneg_left (sub_le_sub (pow_le_pow_right₀ P.big.le h) (le_refl 1)) P.cp.le
lemma up (j : ℕ) : 0 < P.u j := add_pos_of_nonneg_of_pos (P.mp _) P.hpos
lemma vp (j : ℕ) : 0 < P.v j := by
  have := P.up j; have := P.ap; have := P.hpos; have := P.a1;unfold v;positivity
lemma lp (j : ℕ) : 0 < P.l j := by
  have := P.up j; have := P.vp j; have := P.hpos;unfold l;positivity
lemma margin_pos : 0 < P.margin := lt_min P.ap P.a1
lemma Rbig : 1 ≤ P.R := by
  rw [R,le_div_iff₀ P.margin_pos]
  linarith [show P.margin ≤ P.α from min_le_left _ _,P.asmall,P.cp,P.hpos,P.bp]

lemma recurse (j : ℕ) : 1+P.l j + P.u j ≤ P.m (j+1) := by
  have ht : P.m (j+1) = P.B*P.m j + P.C*(P.B-1) := by
    rw [m,m,pow_succ];ring
  rw [ht]
  have hh : 1+P.l j+P.u j = P.B*P.m j + P.C := by
    rw [l,v,u,P.base,C]
    ring
  rw [hh]
  exact add_le_add le_rfl (le_mul_of_one_le_right P.cp.le (by linarith [P.two]))

variable {x : ℝ}
def threshold (x : ℝ) (i : ℕ) := x ^ (-P.u i)
def places (x : ℝ) (i : ℕ) := ⌈(x^P.l i)^2⌉₊
def width (x : ℝ) (i : ℕ) := x ^ P.v i
def tolerance (x : ℝ) := x ^ (-P.h)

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

lemma smooth (hx : 1000 ≤ x) (i : ℕ) :
    100*Real.sqrt (P.places x i) ≤ x^P.m (i+1)*P.threshold x i := by
  have h : 1 ≤ x := by linarith
  have hp : 0 < x := by linarith
  refine (mul_le_mul_of_nonneg_left (P.slots h i).2 (by norm_num : (0:ℝ) ≤ 100)).trans ?_
  refine le_trans (b := x*x^P.l i) (by nlinarith [Real.rpow_pos_of_pos hp (P.l i)]) ?_
  nth_rw 1 [← Real.rpow_one x]
  rw [threshold,← Real.rpow_add hp,← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le h (by linarith [P.recurse i])

lemma pay (hx : 0 < x) (i : ℕ) :
    (1/P.width x i)^(1-P.α) * ((x^2)^2/P.threshold x i)^P.α = P.tolerance x := by
  rw [width,threshold,tolerance,one_div,← Real.rpow_neg hx.le,
    ← Real.rpow_mul hx.le,← pow_mul,← Real.rpow_natCast,
    ← Real.rpow_sub hx,← Real.rpow_mul hx.le,← Real.rpow_add hx]
  congr 1
  have := P.a1
  unfold v
  push_cast
  field_simp
  ring

end Parameters

end SharpMetricCotype.Book
