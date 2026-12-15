import SharpMetricCotype.Gaussian.Scale
noncomputable section
open Finset Real MeasureTheory
open scoped BigOperators Topology
namespace SharpMetricCotype.Gaussian
open Endpoint
variable {I : Type} [Fintype I] {J : Type} [Fintype J] {τ L r s t δ η n : ℝ}


lemma dot_sub (x y v : I → ℝ) : dot (x-y) v = dot x v - dot y v := by
  simp [dot,sub_mul,sum_sub_distrib]
lemma dot_add (x y v : I → ℝ) : dot x (y+v) = dot x y + dot x v := by
  simp [dot,mul_add,sum_add_distrib]

lemma segment {m : ℕ} (p : Score I m L τ) (w v : I → ℝ)
    {c d : ℝ} (hd : ∀ u ∈ Set.Icc (0:ℝ) 1, |dot (p.G (w+u • v)) v-c| ≤ d) :
    |p.H (w+v)-p.H w-c| ≤ d := by
  let f := fun u : ℝ => p.H (w+u • v)-u*c
  let g := fun u : ℝ => dot (p.G (w+u • v)) v-c
  let U := Set.Icc (0:ℝ) 1
  have he (u : ℝ) (_ : u ∈ U) : HasDerivWithinAt f (g u) U u := by
    apply HasDerivAt.hasDerivWithinAt
    simpa [f,g] using! (p.along w v u).sub ((hasDerivAt_id' u).mul_const c)
  have hg (u : ℝ) (hu : u ∈ U) : ‖g u‖ ≤ d := hd u hu
  have h := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le he hg
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa [f,Real.norm_eq_abs,sub_right_comm] using h

variable {S : J → ℕ} {T R : J → ℝ}
namespace Setup
variable (h : Setup I J n L η δ S T R)
include h

lemma tangent (j : J) (p : Score I (S j) L (T j)) (w v : I → ℝ)
    (hv : ‖v‖ ≤ δ) (hu : size v ≤ 2) :
    |p.H (w+v)-p.H w-dot (p.G w) v| ≤ 2*b L η δ := by
  apply segment
  intro u hu'
  rw [← dot_sub,mul_comm]
  have hx : ‖u • v‖ ≤ δ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hu'.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu'.2).trans hv
  apply (schwarz_abs _ v).trans
  exact mul_le_mul ((le_mul_of_one_le_left (size_nn _) (h.spread j)).trans
    (h.swing j p w (u • v) hx)) hu (size_nn _) h.bp.le

lemma stationary (j : J) (p : Score I (S j) L (T j)) (w v : I → ℝ) (hv : ‖v‖ ≤ δ) :
    |p.H (w+v)-p.H w| ≤ 8*δ/T j := by
  rw [← sub_zero (p.H _-p.H _)]
  apply segment
  intro u _
  rw [sub_zero]
  unfold dot
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul]
  refine (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    ((show |v i| ≤ ‖v‖ from norm_le_pi_norm v i).trans hv) (abs_nonneg _))).trans ?_
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (p.one _) h.step.1.le).trans_eq (by ring)

lemma drift (j : J) (p : Score I (S j) L (T j)) (w v : I → ℝ) (hu : size v ≤ 2) :
    |dot (p.G w) v| ≤ 2*a L η := by
  rw [mul_comm]
  exact (schwarz_abs _ _).trans (mul_le_mul ((le_mul_of_one_le_left (size_nn _)
    (h.spread j)).trans (h.base j p w)) hu (size_nn _) h.ap.le)
end Setup

end SharpMetricCotype.Gaussian
