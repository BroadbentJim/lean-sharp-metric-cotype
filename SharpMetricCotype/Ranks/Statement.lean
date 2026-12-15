import SharpMetricCotype.Ranks.Derivative
import SharpMetricCotype.Ranks.Approximation
import SharpMetricCotype.Ranks.Density

/-! The noisy ranks lemma of §2. We write the number of places as k+1
so that even at the type level a rank always has a positive denominator.
The norm on the input Pi type is the maximum norm. -/
noncomputable section
open Finset MeasureTheory Real
open scoped BigOperators Topology
namespace SharpMetricCotype.Ranks

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {ρ T : ℝ}

/-- Average of the top k+1 absolute entries after capping at T. -/
def R (hk : k+1 ≤ Fintype.card I) (T : ℝ) (x : I → ℝ) :=
  top hk T x / ((k+1:ℕ):ℝ)
/-- Smooth by independent Laplace variables of scale ρ. -/
def A (hk : k+1 ≤ Fintype.card I) (ρ T : ℝ) (x : I → ℝ) :=
  ∫ z, R hk T (x+z) ∂joint I (noise ρ)

variable (hk : k+1 ≤ Fintype.card I)
lemma A_eq (ρ T : ℝ) (x : I → ℝ) :
    A hk ρ T x = thermal hk (noise ρ) T x / ((k+1:ℕ):ℝ) := by
  simp only [A,R,thermal,integral_div]

lemma approximation (hρ : 0 < ρ) (hT : 0 ≤ T) (x : I → ℝ) :
    |A hk ρ T x-R hk T x| ≤ ρ*(1+log ((Fintype.card I:ℝ)/((k+1:ℕ):ℝ))) := by
  let := probability hρ
  let s : ℝ := ↑(k+1:ℕ)
  let d := (Fintype.card I:ℝ)
  have hs : 0 < s := by unfold s; positivity
  have hsd : s ≤ d := by unfold s d; exact_mod_cast hk
  have hd := hs.trans_le hsd
  let a := ρ*log (d/s)
  have ha : 0 ≤ a := mul_nonneg hρ.le (Real.log_nonneg ((one_le_div hs).mpr hsd))
  have he : exp (-a/ρ) = s/d := by
    rw [neg_div,exp_neg,show a/ρ = log (d/s) by unfold a;field_simp,
      Real.exp_log (by positivity),inv_div]
  rw [A_eq,R,← sub_div,abs_div,abs_of_pos hs,div_le_iff₀ hs]
  refine (approx hk (tails hρ) hT x ha).trans_eq ?_
  rw [he]
  change s*a+d*(ρ*(s/d)) = ρ*(1+log (d/s))*s
  unfold a;field_simp;ring

/-- All conclusions of the noisy ranks lemma, with the explicit density
in `noise` and full derivative in the maximum norm. -/
theorem noisy_ranks (hρ : 0 < ρ) (hT : 0 < T) :
    let s : ℝ := ↑(k+1:ℕ)
    ContDiff ℝ 1 (A hk ρ T) ∧
    ∃ g : (I → ℝ) → I → ℝ,
      (∀ x v, fderiv ℝ (A hk ρ T) x v = ∑ i, g x i * v i) ∧
      (∀ x, ∑ i, |g x i| ≤ 1) ∧
      (∀ x, Real.sqrt (∑ i, g x i ^ 2) ≤ 1/Real.sqrt s) ∧
      (∀ x v, Real.sqrt (∑ i, (g (x+v) i-g x i)^2) ≤ 8*‖v‖/(ρ*Real.sqrt s)) ∧
      (∀ x, A hk ρ T 0 ≤ A hk ρ T x) ∧ g 0 = 0 ∧
      ∀ x, |A hk ρ T x - R hk T x| ≤ ρ*(1+log ((Fintype.card I:ℝ)/s)) := by
  intro s
  let := probability hρ
  have hm := tails hρ
  have ht := hT.le
  have hs : 0 < s := by unfold s; positivity
  have hs' := Real.sqrt_pos_of_pos hs
  let G := score hk (noise ρ) ρ T
  have he : A hk ρ T = fun x => s⁻¹ * thermal hk (noise ρ) T x := by
    ext x;rw [A_eq,inv_mul_eq_div]
  refine ⟨?_,fun x i => G x i/s,?_,?_,?_,?_,?_,?_,approximation hk hρ ht⟩
  · rw [he];exact contDiff_const.mul (smooth hk hm ht)
  · intro x v
    have h := (differentiable hk hm ht x).const_smul s⁻¹
    rw [he]
    change fderiv ℝ (s⁻¹ • thermal hk (noise ρ) T) x v = _
    rw [h.fderiv,smul_apply,smul_eq_mul,pairing_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by unfold G;ring
  · intro x
    simp only [abs_div,abs_of_pos hs,← sum_div]
    rw [div_le_one hs]
    exact (sum_le_sum fun i _ => score_le hk hm x i T).trans (tickets_total hk hm x)
  · intro x
    simp only [div_pow,← sum_div]
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,(div_le_div_of_nonneg_right (score_energy hk hm T x)
      (sq_nonneg s)).trans_eq ?_⟩
    rw [div_pow,Real.sq_sqrt hs.le]
    change s/s^2 = _
    field_simp
  · intro x v
    simp only [← sub_div,div_pow,← sum_div]
    rw [Real.sqrt_le_iff]
    have h := score_energy_move hk hm T x (x+v)
    rw [add_sub_cancel_left] at h
    refine ⟨by positivity,(div_le_div_of_nonneg_right h (sq_nonneg s)).trans_eq ?_⟩
    rw [div_pow (8*‖v‖) (ρ*Real.sqrt s),mul_pow ρ,Real.sq_sqrt hs.le]
    change (8*‖v‖/ρ)^2 * s / s^2 = _
    field_simp
  · intro x
    rw [A_eq,A_eq];exact div_le_div_of_nonneg_right (minimum hk hm ht _) hs.le
  ext i
  simp [G,score,change]

end SharpMetricCotype.Ranks
