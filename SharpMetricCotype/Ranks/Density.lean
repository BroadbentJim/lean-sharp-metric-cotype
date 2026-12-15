import SharpMetricCotype.Ranks.Tail
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
noncomputable section
open Finset MeasureTheory Real
open scoped BigOperators Topology
namespace SharpMetricCotype.Ranks

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {ρ T : ℝ}

open Set
def noise (ρ : ℝ) : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (-|x|/ρ)/(2*ρ)))

lemma noise_right (hp : 0 < ρ) {a : ℝ} (ha : 0 ≤ a) :
    noise ρ (Ioi a) = ENNReal.ofReal (Real.exp (-a/ρ)/2) := by
  have h : -1/ρ < 0 := by exact div_neg_of_neg_of_pos (by norm_num) hp
  rw [noise,withDensity_apply _ measurableSet_Ioi]
  let f := fun x : ℝ => exp ((-1/ρ)*x) / (2*ρ)
  have he : EqOn (fun x : ℝ => ENNReal.ofReal (exp (-|x|/ρ)/(2*ρ)))
      (fun x => ENNReal.ofReal (f x)) (Ioi a) := by
    intro x hx
    dsimp only
    rw [abs_of_nonneg (ha.trans (le_of_lt hx)),show -x/ρ = -1/ρ*x by ring]
  rw [setLIntegral_congr_fun measurableSet_Ioi he,← ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_exp_mul_Ioi h a).div_const (2*ρ)) (Filter.Eventually.of_forall fun _ => by
      dsimp; positivity),integral_div,integral_exp_mul_Ioi h,show -1/ρ*a = -a/ρ by ring]
  congr 1;field_simp

lemma noise_left (hp : 0 < ρ) {a : ℝ} (ha : a ≤ 0) :
    noise ρ (Iic a) = ENNReal.ofReal (Real.exp (a/ρ)/2) := by
  have h : 0 < 1/ρ := by positivity
  rw [noise,withDensity_apply _ measurableSet_Iic]
  let f := fun x : ℝ => exp ((1/ρ)*x) / (2*ρ)
  have he : EqOn (fun x : ℝ => ENNReal.ofReal (exp (-|x|/ρ)/(2*ρ)))
      (fun x => ENNReal.ofReal (f x)) (Iic a) := by
    intro x hx
    dsimp only
    rw [abs_of_nonpos (le_trans hx ha),neg_neg,show x/ρ = 1/ρ*x by ring]
  rw [setLIntegral_congr_fun measurableSet_Iic he,← ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_exp_mul_Iic h a).div_const (2*ρ)) (Filter.Eventually.of_forall fun _ => by
      dsimp;positivity),integral_div,integral_exp_mul_Iic h,show 1/ρ*a = a/ρ by ring]
  congr 1;field_simp

lemma probability (hp : 0 < ρ) : IsProbabilityMeasure (noise ρ) := by
  constructor
  rw [← (show Iic (0:ℝ) ∪ Ioi 0 = Set.univ from Iic_union_Ioi),measure_union (show Disjoint (Iic (0:ℝ)) (Ioi 0) from Set.disjoint_left.mpr fun x h h' => (not_lt_of_ge (show x ≤ (0:ℝ) from h)) (show (0:ℝ) < x from h')) measurableSet_Ioi,
    noise_left hp le_rfl,noise_right hp le_rfl,← ENNReal.ofReal_add (by positivity) (by positivity)]
  norm_num

lemma tails (hp : 0 < ρ) : Laplace (noise ρ) ρ := by
  let := probability hp
  refine ⟨hp,?_,?_⟩
  · intro a
    change (noise ρ).real (Ioi a) = _
    rcases le_total 0 a with h|h
    · rw [measureReal_def,noise_right hp h,ENNReal.toReal_ofReal (by positivity),Q_right h]
    rw [← compl_Iic,measureReal_compl measurableSet_Iic,probReal_univ,
      measureReal_def,noise_left hp h,ENNReal.toReal_ofReal (by positivity),Q_left h]
  intro a
  have e : {z : ℝ | a < -z} = Iio (-a) := by ext z; change a < -z ↔ z < -a;constructor <;> intro h <;> linarith
  have eq : noise ρ (Iio (-a)) = noise ρ (Iic (-a)) := by
    rw [noise,withDensity_apply _ measurableSet_Iio,withDensity_apply _ measurableSet_Iic]
    rw [Measure.restrict_congr_set (Iio_ae_eq_Iic (μ := volume) (a := -a))]
  rw [e,measureReal_def,eq,← measureReal_def]
  rcases le_total 0 a with h|h
  · rw [measureReal_def,noise_left hp (by linarith),ENNReal.toReal_ofReal (by positivity),Q_right h]
  rw [← compl_Ioi,measureReal_compl measurableSet_Ioi,probReal_univ,
    measureReal_def,noise_right hp (by linarith),ENNReal.toReal_ofReal (by positivity),Q_left h,neg_neg]

end SharpMetricCotype.Ranks
