import SharpMetricCotype.Endpoint.Euclid
import SharpMetricCotype.Ranks.Statement
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi
noncomputable section
open Finset Real MeasureTheory
open scoped BigOperators Topology
namespace SharpMetricCotype.Gaussian
open Endpoint
variable {I : Type} [Fintype I] {J : Type} [Fintype J] {τ L r s t δ η n : ℝ}

open ProbabilityTheory
def normal (r : ℝ) := gaussianReal 0 ⟨r^2,sq_nonneg r⟩
instance normalProb (r : ℝ) : IsProbabilityMeasure (normal r) :=
  instIsProbabilityMeasureGaussianReal _ _
def block (I : Type) [Fintype I] (r : ℝ) :=
  Measure.pi (fun _ : I => normal r)
def law (I : Type) [Fintype I] (R : J → ℝ) := Measure.pi (fun j => block I (R j))
instance blockProb (I : Type) [Fintype I] (r : ℝ) : IsProbabilityMeasure (block I r) := by
  constructor
  rw [block,Measure.pi_univ]
  exact prod_eq_one fun i _ => (instIsProbabilityMeasureGaussianReal 0 ⟨r^2,sq_nonneg _⟩).measure_univ
instance lawProb (I : Type) [Fintype I] (R : J → ℝ) : IsProbabilityMeasure (law I R) := by
  unfold law;infer_instance

def dot (g y : I → ℝ) := ∑ i, g i*y i
lemma dot_cont (g : I → ℝ) : Continuous (dot g) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_apply _)

lemma projected (R : J → ℝ) (j : J) (g : I → ℝ) (u : ℝ) :
    (∫ y, exp (u*dot g (y j)) ∂law I R) = exp ((u*(R j*size g))^2/2) := by
  classical
  have he : (law I R).map (Function.eval j) = block I (R j) := by
    rw [law,Measure.pi_map_eval]
    simp
  have hm := (continuous_const (y := u) |>.mul (dot_cont g)).rexp.measurable
  have h := integral_map (μ := law I R) (φ := Function.eval j)
    (measurable_pi_apply j).aemeasurable hm.aestronglyMeasurable
  rw [he] at h
  refine h.symm.trans ?_
  have h1 (y : I → ℝ) : exp (u*dot g y) = ∏ i, exp ((u*g i)*y i) := by
    simp only [dot,mul_sum,exp_sum,mul_assoc]
  change (∫ y, exp (u*dot g y) ∂block I (R j)) = _
  simp_rw [h1]
  have hp := integral_fintype_prod_eq_prod (E := fun _ : I => ℝ) (mE := fun _ => inferInstance)
    (μ := fun _ : I => normal (R j)) (fun i z => exp ((u*g i)*z))
  rw [block,hp]
  have h2 (i : I) : (∫ z : ℝ, exp ((u*g i)*z) ∂normal (R j)) =
      exp ((u^2*R j^2/2)*g i^2) := by
    have ha := mgf_gaussianReal (μ := 0) (v := ⟨R j^2,sq_nonneg _⟩) HasLaw.id (u*g i)
    refine ha.trans ?_
    congr 1;change 0*(u*g i)+R j^2*(u*g i)^2/2 = _;ring
  simp_rw [h2]
  rw [← exp_sum,← mul_sum,← size_sq]
  congr 1;ring

lemma penalty (R : J → ℝ) (j : J) (g : I → ℝ) (hr : 0 ≤ R j)
    (ht : 0 < t) (hs : R j*size g ≤ t) (hl : 65536 ≤ L) :
    ∃ e : (J → I → ℝ) → ℝ, Integrable e (law I R) ∧ (∀ y, 0 ≤ e y) ∧
      (∫ y, e y ∂law I R) ≤ 2*exp (-(4*L)) ∧
      ∀ y, e y < 1 → |dot g (y j)| ≤ L/90*t := by
  have hp : 0 < L := by linarith
  let u := L/90/t
  let c := u*(L/90*t)
  have hu : 0 < u := by unfold u;positivity
  let f (v : ℝ) (y : J → I → ℝ) := exp (v*dot g (y j))
  have h (v : ℝ) : (∫ y, f v y ∂law I R) = exp ((v*(R j*size g))^2/2) :=
    projected _ _ _ _
  have hi (v : ℝ) : Integrable (f v) (law I R) := by
    by_contra hn
    have ha := h v
    rw [integral_undef hn] at ha
    exact (exp_pos _).ne ha
  let e := fun y => (exp c)⁻¹*(f u y + f (-u) y)
  refine ⟨e,((hi u).add (hi (-u))).const_mul _,fun _ => by unfold e f;positivity,?_,?_⟩
  · unfold e
    rw [integral_const_mul,integral_add (hi u) (hi (-u)),h,h,neg_mul,neg_sq,
      ← two_mul,mul_left_comm,← exp_neg,← exp_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Real.exp_le_exp]
    have hh := pow_le_pow_left₀ (mul_nonneg hu.le (mul_nonneg hr (size_nn g)))
      (mul_le_mul_of_nonneg_left hs hu.le) 2
    have h1 : u*t = L/90 := by unfold u;field_simp
    rw [h1] at hh
    rw [show c = L/90*(L/90) by unfold c;rw [mul_left_comm,h1]]
    nlinarith
  intro y hy
  unfold e at hy
  rw [inv_mul_lt_iff₀ (by positivity),mul_one] at hy
  have h1 := Real.exp_lt_exp.mp (lt_of_le_of_lt
    (le_add_of_nonneg_right (show 0 ≤ f (-u) y by unfold f;positivity)) hy)
  have h2 := Real.exp_lt_exp.mp (lt_of_le_of_lt
    (le_add_of_nonneg_left (show 0 ≤ f u y by unfold f;positivity)) hy)
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ hu <;> unfold c at * <;> linarith

end SharpMetricCotype.Gaussian
