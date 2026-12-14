module

public import SharpMetricCotype.Joint

@[expose] public section
noncomputable section
namespace SharpMetricCotype
open MeasureTheory ProbabilityTheory Finset Enflo
open scoped ENNReal BigOperators RealInnerProductSpace

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {k n m : ℕ} {h K A q : ℝ}

def tailC (a : ℕ) : ℝ := ∫ x : ℝ, |x|^a ∂gauss
def maxBound (t : ℝ) (a : ℕ) (z : Vec k) :=
  t + (∑ i, |z i| ^ a) / t^(a-1)

theorem tailC_nn (a : ℕ) : 0 ≤ tailC a := integral_nonneg (fun _ => by positivity)

theorem maxBound_le {t : ℝ} (ht : 1 ≤ t) {a : ℕ} (ha : 0 < a) (z : Vec k) (i : Fin k) :
    |z i| ≤ maxBound t a z := by
  have ht' : 0 < t := by linarith
  unfold maxBound
  rcases le_total |z i| t with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  refine le_add_of_nonneg_of_le ht'.le ((le_div_iff₀ (by positivity)).mpr ?_)
  calc
    _ ≤ |z i| * |z i|^(a-1) := by gcongr
    _ = |z i|^a := by rw [← pow_succ', Nat.sub_add_cancel ha]
    _ ≤ _ := single_le_sum (f := fun j => |z j|^a) (fun _ _ => by positivity) (mem_univ i)

theorem maxBound_int {t : ℝ} (ht : 1 ≤ t) {a : ℕ} (ha : 0 < a) (hk : (k:ℝ) = t^a) :
    Integrable (maxBound (k := k) t a) (law k) ∧
      (∫ z, maxBound t a z ∂law k) = t * (1+tailC a) := by
  have ht' : 0 < t := by linarith
  have hm : MemLp (id : ℝ → ℝ) (a:ℝ≥0∞) gauss := by
    simpa only [ENNReal.coe_natCast,gauss] using
      (memLp_id_gaussianReal (μ := 0) (v := 1) (a : NNReal))
  have hi : Integrable (fun x : ℝ => |x|^a) gauss := by
    simpa only [Real.norm_eq_abs,id_eq] using hm.integrable_norm_pow ha.ne'
  have hj (i : Fin k) : Integrable (fun z => |z i|^a) (law k) :=
    (measurePreserving_eval (fun _ => gauss) i).integrable_comp_of_integrable hi
  have hj' (i : Fin k) : (∫ z, |z i|^a ∂law k) = tailC a := by
    have hp := measurePreserving_eval (fun _ => gauss) i
    have he := integral_map hp.measurable.aemeasurable (f := fun x : ℝ => |x|^a)
      (by rw [hp.map_eq]; exact hi.aestronglyMeasurable)
    rw [hp.map_eq] at he
    exact he.symm
  have hs := integrable_finsetSum univ (fun i _ => hj i)
  refine ⟨(integrable_const t).add (hs.div_const _), ?_⟩
  unfold maxBound
  rw [integral_add (integrable_const _) (hs.div_const _), integral_div,
    integral_finsetSum _ (fun i _ => hj i)]
  simp only [hj', integral_const, probReal_univ, one_smul, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, hk]
  have hu : t^a = t^(a-1)*t := by rw [← pow_succ, Nat.sub_add_cancel ha]
  rw [hu]
  field_simp

end SharpMetricCotype
