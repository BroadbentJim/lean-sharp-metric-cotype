import SharpMetricCotype.Gaussian.Block
noncomputable section
open Finset Real MeasureTheory
open scoped BigOperators Topology
namespace SharpMetricCotype.Gaussian
open Endpoint
variable {I : Type} [Fintype I] {J : Type} [Fintype J] {τ L r s t δ η n : ℝ}


variable {S : J → ℕ} {T R : J → ℝ} [DecidableEq J]
namespace Setup
variable (h : Setup I J n L η δ S T R)
include h

omit [DecidableEq J] in
lemma tail :
    L^2*(n^2*((Fintype.card J:ℝ)*(4*exp (-(4*L))))) ≤ 1/2*(η*δ) := by
  have hp : 0 < n := by linarith [h.pos]
  have hl := h.lp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.small (by norm_num))
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h.depth (by positivity)) (sq_nonneg n)) (sq_nonneg L)) ?_
  have hl' := Real.pow_div_factorial_le_exp L hl.le 3
  norm_num [Nat.factorial] at hl'
  have hm := mul_le_mul (pow_le_pow_left₀ (by positivity) h.log 3) hl'
    (by positivity) (by positivity)
  rw [← Real.exp_nat_mul,← Real.exp_add,
    show (↑(3:ℕ):ℝ)*L+L = 4*L by norm_num;ring] at hm
  rw [exp_neg]
  field_simp
  rw [mul_comm L 4]
  linarith [show 0 ≤ L^3*n^3 by positivity]

omit [DecidableEq J] in
lemma head : L^2*((Fintype.card J:ℝ)*overhead L η δ) ≤ 23/2*(η*δ) := by
  have hl := h.lp
  have he := h.eta.1
  have hd := h.step.1
  unfold overhead b
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.depth
    (by positivity)) (sq_nonneg L)).trans ?_
  field_simp
  linarith [h.large]

lemma budget (M : Finset J) :
    L^2*((∑ j, cost L η δ T M j)+n^2*((Fintype.card J:ℝ)*(4*exp (-(4*L))))) ≤
      12*(δ*(η + ∑ j ∈ Mᶜ, D L (T j))) := by
  have hd := h.step.1
  have hl := h.lp
  have hh : 0 ≤ ∑ j ∈ Mᶜ, D L (T j) :=
    sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (h.radius j).1.le
  have he : L^2*(∑ j, if j ∈ M then (0:ℝ) else 8*δ/T j) =
      8*δ*∑ j ∈ Mᶜ, D L (T j) := by
    rw [show Mᶜ = univ.filter (fun j => j ∉ M) by ext;simp,sum_filter]
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun j _ => by
      by_cases hj : j ∈ M <;> simp [hj,D];ring
  simp only [cost,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  linarith only [h.tail,h.head,he,mul_nonneg hd.le hh]
end Setup

end SharpMetricCotype.Gaussian
