import SharpMetricCotype.Gaussian.Table
noncomputable section
open Finset Real MeasureTheory
open scoped BigOperators Topology
namespace SharpMetricCotype.Gaussian.Square
open Endpoint Endpoint.Observation
variable {I S Ω : Type} [Fintype I] [Fintype Ω]
    {r R η : ℝ} {X : S → I → ℝ}


structure Data (r : ℝ) (X : S → I → ℝ) (Ω : Type) [Fintype Ω] where
  p : Ω → Probe S → ℝ
  total : ∀ u, ∑ w, p w u = 1
  row : ∀ w, Row r X (p w)

namespace Data
variable (B : Data r X Ω)

def obs : Observation S Ω where
  root x w := √(B.p w (atom x))
  pos _ _ := Real.sqrt_nonneg _
  unit x := by
    simp only [Real.sq_sqrt ((B.row _).pos _)]
    exact B.total _

lemma sqroot (x : S) (w : Ω) : B.obs.root x w ^ 2 = B.p w (atom x) :=
  Real.sq_sqrt ((B.row _).pos _)

lemma affinity (x y : S) : B.obs.affinity x y = overlap r (X x) (X y) := by
  have he (w : Ω) : B.obs.root x w * B.obs.root y w =
      overlap r (X x) (X y)*B.p w (x,x,y) := by
    have h1 := B.obs.pos x w
    have h2 := B.obs.pos y w
    have h3 := (B.row w).pos (x,x,y)
    apply (sq_eq_sq₀ (mul_nonneg h1 h2) (mul_nonneg (exp_pos _).le h3)).mp
    rw [mul_pow,B.sqroot,B.sqroot,(B.row w).affinity];rfl
  simp only [Observation.affinity,he,← mul_sum,B.total,mul_one]

lemma distance (hr : 0 < r) (x y : S) :
    size (B.obs.root x-B.obs.root y)^2 ≤ disp (X x) (X y)/(4*r^2) := by
  have he : size (B.obs.root x-B.obs.root y)^2 =
      2-2*B.obs.affinity x y := by
    rw [size_sq]
    simp only [Pi.sub_apply,sub_sq,sum_add_distrib,sum_sub_distrib,B.obs.unit,
      mul_assoc,← mul_sum,Observation.affinity]
    ring
  rw [he,B.affinity,overlap]
  refine le_trans (b := 2-2*(-disp (X x) (X y)/(8*r^2)+1)) (by linarith only [Real.add_one_le_exp (-disp (X x) (X y)/(8*r^2))]) ?_
  field_simp;linarith

def score (w : Ω) (x : S) := -B.p w (atom x)

lemma favour (x y z : S) :
    (∑ w, if B.score w z ≤ B.score w y then B.obs.root x w ^ 2 else 0) ≤
      factor r (X x) (X y) (X z) := by
  let A := factor r (X x) (X y) (X z)
  have hp : 0 < A := exp_pos _
  calc
    _ ≤ ∑ w, A * B.p w (x,y,z) := by
      apply sum_le_sum
      intro w _
      have ha := (B.row w).pos (x,y,z)
      split
      · rename_i h
        have hz := (B.row w).pos (atom z)
        rw [B.sqroot]
        rcases hz.eq_or_lt with he|he
        · have hx := (B.row w).compare x z x
          rw [← he,mul_zero,← pow_succ] at hx
          rw [eq_zero_of_pow_eq_zero hx]
          exact mul_nonneg hp.le ha
        apply le_of_sq_le_sq _ (mul_nonneg hp.le ha)
        apply le_of_mul_le_mul_right _ he
        rw [(B.row w).compare]
        exact mul_le_mul_of_nonneg_left (neg_le_neg_iff.mp h) (sq_nonneg _)
      exact mul_nonneg hp.le ha
    _ = _ := by rw [← mul_sum,B.total,mul_one]

lemma beat (hr : 0 < r) (hR : exp (-R^2/(8*r^2)) ≤ η^2/2) (x y z : S)
    (hy : x = y ∨ η^2/2 < B.obs.affinity x y) (hz : 16*R^2 < disp (X x) (X z)) :
    ∑ w, (if B.score w z ≤ B.score w y then B.obs.root x w ^ 2 else 0) ≤ η^4/2 := by
  have hxy : disp (X x) (X y) ≤ R^2 := by
    rcases hy with rfl|h
    · simp [disp,sq_nonneg]
    rw [B.affinity,overlap] at h
    have e := (div_lt_div_iff_of_pos_right (by positivity : 0 < 8*r^2)).mp
      (Real.exp_lt_exp.mp (hR.trans_lt h))
    linarith
  have ht : disp (X y) (X z) ≤ 3*disp (X x) (X y) + 3/2*disp (X x) (X z) := by
    unfold disp
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    nlinarith only [sq_nonneg (2*X y i+X z i-3*X x i)]
  refine (B.favour x y z).trans (le_trans (b := (exp (-R^2/(8*r^2)))^2) ?_ ?_)
  · rw [factor,sq (exp _),← exp_add,← add_div,Real.exp_le_exp]
    exact div_le_div_of_nonneg_right (by linarith [sq_nonneg R]) (by positivity)
  exact (pow_le_pow_left₀ (exp_pos _).le hR 2).trans (by nlinarith [sq_nonneg (η^2)])
end Data

end SharpMetricCotype.Gaussian.Square
