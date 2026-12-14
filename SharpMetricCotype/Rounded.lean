module

public import SharpMetricCotype.Reflection
public import SharpMetricCotype.Offset
public import SharpMetricCotype.Basic

@[expose] public section

noncomputable section
namespace SharpMetricCotype
open MeasureTheory ProbabilityTheory Enflo
open scoped RealInnerProductSpace

variable {b : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
abbrev Coord (b : ℕ) := EuclideanSpace ℝ (Fin b)

def cells (h : ℝ) (J : Fin b → ℝ) (z : Coord b) : Fin b → ℤ :=
  fun i => ⌊(h * z i + J i) / 2⌋

theorem cell_diff (x y : ℝ) :
    |(⌊x⌋:ℝ) - (⌊y⌋:ℝ)| ≤ 1 + |x-y| := by
  have a := Int.floor_le x
  have b := Int.floor_le y
  have c := Int.lt_floor_add_one x
  have d := Int.lt_floor_add_one y
  exact abs_le.mpr ⟨by linarith [neg_le_abs (x-y)], by linarith [le_abs_self (x-y)]⟩

/-- Integrability follows from boundedness on the integer lattice. -/
theorem cells_integrable {h K : ℝ} {G : (Fin b → ℤ) → Y} (hG : ∀ a, ‖G a‖ ≤ K)
    (J : Fin b → ℝ) (L : Coord b →L[ℝ] ℝ) :
    Integrable (fun z => L z • G (cells h J z)) (stdGaussian (Coord b)) := by
  have hm : Measurable (cells h J) := by
    apply Measurable.of_eval
    intro i
    unfold cells
    fun_prop
  have hg : Continuous G := continuous_of_discreteTopology
  have hs := hg.stronglyMeasurable.comp_measurable hm
  have hi : Integrable (fun z => L z) (stdGaussian (Coord b)) :=
    (IsGaussian.memLp_two_id.continuousLinearMap_comp L).integrable (by norm_num)
  apply (hi.norm.mul_const K).mono' (L.continuous.stronglyMeasurable.smul hs).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z => by
    change ‖L z • G (cells h J z)‖ ≤ ‖L z‖ * K
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hG _) (norm_nonneg _)

end SharpMetricCotype
