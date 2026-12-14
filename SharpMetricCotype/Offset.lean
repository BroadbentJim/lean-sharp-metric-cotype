module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Tactic

@[expose] public section

/-! Averaging the Gaussian score over one rounding cell gives an exact
finite difference, without differentiating the possibly discontinuous test. -/
noncomputable section
namespace SharpMetricCotype
open MeasureTheory ProbabilityTheory

abbrev density := gaussianPDFReal 0 1

theorem score_integrable : Integrable (fun x => x * density x) := by
  have h := (integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  convert h using 1
  ext x
  simp only [density, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  rw [show -(x^2) / 2 = -(1/2) * x^2 by ring]
  ring

theorem offset_deriv (x t : ℝ) :
    HasDerivAt (fun s => density (x-s)) ((x-t) * density (x-t)) t := by
  simp only [density, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  have h := (((((hasDerivAt_id' t).const_sub x).pow 2).neg).div_const 2).exp
  convert h.const_mul (Real.sqrt (2 * Real.pi))⁻¹ using 1
  simp only [Pi.neg_apply, Pi.pow_apply]
  ring

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

set_option maxHeartbeats 800000 in

/-- The offset is in standard deviations. Set a = 2/h and F(x) equal
to a translate by the largest even integer at most h*x. -/
theorem offset_identity {a : ℝ} (ha : 0 ≤ a) {F : ℝ → Y}
    (hF : StronglyMeasurable F) {K : ℝ} (hK : ∀ x, ‖F x‖ ≤ K) :
    (∫ t in (0:ℝ)..a, ∫ x, (x * density x) • F (x+t)) =
      ∫ x, density x • (F (x+a) - F x) := by
  let μ := volume.restrict (Set.Ioc (0:ℝ) a)
  let w := fun x => x * density x
  have hw : Integrable w := score_integrable
  have wc : Continuous w := by
    unfold w density
    rw [gaussianPDFReal_def]
    fun_prop
  have hprod : Integrable (fun z : ℝ × ℝ => w (z.2-z.1)) (μ.prod volume) := by
    apply (integrable_prod_iff (by exact
      (wc.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable)).mpr
    constructor
    · apply Filter.Eventually.of_forall
      intro t
      change Integrable (fun x : ℝ => w (x-t)) volume
      exact (measurePreserving_sub_right volume t).integrable_comp_of_integrable (g := w) hw
    · have hm (t : ℝ) :
          (∫ x, ‖w (x-t)‖) = ∫ x, ‖w x‖ := integral_sub_right_eq_self (fun x => ‖w x‖) t
      simp_rw [hm]
      exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hi : Integrable (Function.uncurry (fun t x => w (x-t) • F x)) (μ.prod volume) :=
    hprod.smul_bdd K (hF.comp_measurable measurable_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => hK z.2)
  have hs (t : ℝ) : (∫ x, w x • F (x+t)) = ∫ x, w (x-t) • F x := by
    simpa only [sub_add_cancel] using
      (integral_sub_right_eq_self (fun x => w x • F (x+t)) t (μ := volume)).symm
  have hiF (t : ℝ) : Integrable (fun x => density (x-t) • F x) := by
    have hh : Integrable (fun x => density (x-t)) :=
      (measurePreserving_sub_right volume t).integrable_comp_of_integrable (g := density)
        (integrable_gaussianPDFReal 0 1)
    exact hh.smul_bdd K hF.aestronglyMeasurable (Filter.Eventually.of_forall hK)
  have hbase : Integrable (fun x => density x • F x) :=
    (integrable_gaussianPDFReal 0 1).smul_bdd K hF.aestronglyMeasurable
      (Filter.Eventually.of_forall hK)
  have hshift : Integrable (fun x => density x • F (x+a)) :=
    (integrable_gaussianPDFReal 0 1).smul_bdd K
      (hF.comp_measurable (measurable_id.add_const a)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hK (x+a))
  have ht (x : ℝ) : (∫ t, w (x-t) • F x ∂μ) =
      density (x-a) • F x - density x • F x := by
    have he : (∫ t in (0:ℝ)..a, w (x-t)) = density (x-a) - density (x-0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => density (x-t))
        (fun t _ => offset_deriv x t)
        ((wc.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)
    rw [integral_smul_const, ← sub_smul]
    rw [intervalIntegral.integral_of_le ha, sub_zero] at he
    rw [show (∫ t, w (x-t) ∂μ) = _ from he]
  rw [intervalIntegral.integral_of_le ha]
  change (∫ t, ∫ x, w x • F (x+t) ∂volume ∂μ) = _
  simp_rw [hs]
  rw [integral_integral_swap hi]
  simp_rw [ht, smul_sub]
  rw [integral_sub (hiF a) hbase, integral_sub hshift hbase]
  congr 1
  simpa only [sub_add_cancel] using
    (integral_sub_right_eq_self (fun x => density x • F (x+a)) a (μ := volume))

/-- For a path indexed by even lattice displacements 2l, a random offset
in a single cell yields an exact difference between l+1 and l. -/
theorem offset_lattice {h : ℝ} (hh : 0 < h) (u : ℤ → Y) {K : ℝ}
    (hu : ∀ l, ‖u l‖ ≤ K) :
    (∫ t in (0:ℝ)..(2/h), ∫ x, (x * density x) • u ⌊h*(x+t)/2⌋) =
      ∫ x, density x • (u (⌊h*x/2⌋ + 1) - u ⌊h*x/2⌋) := by
  have hm : Measurable (fun x : ℝ => ⌊h*x/2⌋) := by fun_prop
  have hc : Continuous u := continuous_of_discreteTopology
  have hs : StronglyMeasurable (fun x : ℝ => u ⌊h*x/2⌋) :=
    hc.stronglyMeasurable.comp_measurable hm
  have ht (x : ℝ) : ⌊h*(x+2/h)/2⌋ = ⌊h*x/2⌋ + 1 := by
    rw [show h*(x+2/h)/2 = h*x/2 + 1 by field_simp, Int.floor_add_one]
  simpa only [ht] using offset_identity (by positivity : (0:ℝ) ≤ 2/h)
    hs (fun x => hu ⌊h*x/2⌋)

end SharpMetricCotype
