import SharpMetricCotype.Endpoint.Selector

/-! Only one-dimensional second moments of the noise enter the decoder. -/
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

namespace Observation
variable {S Ω I : Type} [Fintype Ω] [Fintype I] {B : Observation S Ω}
  {η r R : ℝ} {p : S → I → ℝ} {w : Ω → I → ℝ}

def disp (x y : I → ℝ) := ∑ i, (x i - y i)^2
lemma disp_nn (x y : I → ℝ) : 0 ≤ disp x y := sum_nonneg fun _ _ => sq_nonneg _

def project (x y v : I → ℝ) := ∑ i, (x i - y i) * v i

def Covariance (B : Observation S Ω) (p : S → I → ℝ) (w : Ω → I → ℝ) (r : ℝ) : Prop :=
   ∀ x v, ∑ u, (project (w u) (p x) v * B.root x u)^2 ≤ r^2 * ∑ i, v i ^ 2

lemma Covariance.overlap (h : Covariance B p w r) (hr : 0 < r) (x y : S) :
    size (p x - p y) * B.affinity x y ≤ 2*r := by
  let v := p x - p y
  have hu (i j : S) :
      |∑ u, project (w u) (p i) v * B.root i u * B.root j u| ≤ r * size v := by
    refine (schwarz_abs (fun u => project (w u) (p i) v * B.root i u) (B.root j)).trans ?_
    rw [B.one,mul_one]
    apply size_le (mul_nonneg hr.le (size_nn _))
    rw [mul_pow,size_sq]; exact h i v
  have he (u : Ω) : size v ^ 2 =
      project (w u) (p y) v - project (w u) (p x) v := by
    rw [size_sq,project,project,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by simp only [v,Pi.sub_apply];ring
  change size v * _ ≤ _
  rcases (size_nn v).eq_or_lt with h0|h0
  · rw [← h0,zero_mul]; positivity
  apply le_of_mul_le_mul_left _ h0
  rw [← mul_assoc,← sq, affinity,mul_sum]
  calc
    _ = (∑ u, project (w u) (p y) v * B.root y u * B.root x u) -
         ∑ u, project (w u) (p x) v * B.root x u * B.root y u := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun u _ => by rw [he u];ring
    _ ≤ _ := by linarith [(abs_le.mp (hu y x)).2, (abs_le.mp (hu x y)).1]

lemma bisector (u x y z : I → ℝ) :
    disp x z - disp x y - (disp u z - disp u y) = 2 * project u x (z-y) := by
  simp only [disp,project,← sum_sub_distrib,mul_sum,Pi.sub_apply]
  exact sum_congr rfl fun i _ => by ring

lemma triangle (x y z : I → ℝ) : disp z y ≤ 2 * (disp x z + disp x y) := by
  simp only [disp,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun i _ => by nlinarith only [sq_nonneg (2*x i-z i-y i)]

lemma Covariance.beat (h : Covariance B p w r) (hη : 0 < η) (hr : 0 < r)
    (hR : R*η^2 = 4*r) (hR' : 0 < R) (x y z : S)
    (hy : x = y ∨ η^2/2 < B.affinity x y) (hz : 16*R^2 < disp (p x) (p z)) :
    ∑ u, (if disp (w u) (p z) ≤ disp (w u) (p y) then B.root x u ^ 2 else 0) ≤ η^4/2 := by
  have hxy : disp (p x) (p y) ≤ R^2 := by
    rcases hy with hxy|hxy
    · subst y; simp [disp]; positivity
    have hs := size_nn (p x - p y)
    have he : size (p x - p y) ≤ R := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hη)
      nlinarith only [hR,h.overlap hr x y,mul_le_mul_of_nonneg_left hxy.le hs]
    simpa only [size_sq,disp,Pi.sub_apply] using pow_le_pow_left₀ hs he 2
  let d := disp (p x) (p z)
  have hd : 0 < d := lt_trans (by positivity) hz
  have hzy : disp (p z) (p y) ≤ 3*d := by
    unfold d; linarith [triangle (p x) (p y) (p z),sq_nonneg R]
  apply le_of_mul_le_mul_left _ (show 0 < (d/4)^2 by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ u, (project (w u) (p x) (p z - p y) * B.root x u)^2 := by
      apply sum_le_sum
      intro u _
      split
      · rename_i hu
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        apply pow_le_pow_left₀ (by positivity)
        unfold d
        linarith [bisector (w u) (p x) (p y) (p z),sq_nonneg R]
      · rw [mul_zero]; exact sq_nonneg _
    _ ≤ r^2 * disp (p z) (p y) := h x (p z-p y)
    _ ≤ r^2 * (3*d) := mul_le_mul_of_nonneg_left hzy (sq_nonneg _)
    _ ≤ _ := by
      have hm := mul_le_mul_of_nonneg_right hz.le (show 0 ≤ η^4 by positivity)
      have hv : 16 * r^2 = R^2 * η^4 := by linear_combination -(4*r+R*η^2)*hR
      have h1 : 96 * r^2 ≤ d * η^4 := by unfold d; nlinarith only [hm,hv,sq_nonneg r]
      nlinarith only [mul_le_mul_of_nonneg_right h1 hd.le]

end Observation

end SharpMetricCotype.Endpoint
