module

public import SharpMetricCotype.Scalar

@[expose] public section
noncomputable section
namespace SharpMetricCotype
open MeasureTheory ProbabilityTheory Finset Enflo
open scoped ENNReal BigOperators RealInnerProductSpace

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {k n m : ℕ} {h K A q : ℝ}

abbrev law (k : ℕ) := Measure.pi (fun _ : Fin k => gauss)
abbrev Vec (k : ℕ) := Fin k → ℝ
abbrev Lat (k : ℕ) := Fin k → ℤ
def box (h : ℝ) (z : Vec k) : Lat k := fun i => ⌊h * z i⌋
theorem box_meas (h : ℝ) : Measurable (box (k := k) h) := by
  apply Measurable.of_eval
  intro i
  unfold box
  fun_prop

def fresh (i : Fin k) (w : Vec k × ℝ) := Function.update w.1 i w.2
theorem refresh (i : Fin k) :
    MeasurePreserving (fresh i) ((law k).prod gauss) (law k) := by
  have hm : Measurable (fresh i) := by
    apply Measurable.of_eval
    intro j
    by_cases h : j = i
    · subst j; simpa [fresh] using (measurable_snd : Measurable (Prod.snd : Vec k × ℝ → ℝ))
    · simpa [fresh, h, Function.comp_def] using (measurable_pi_apply j).comp
        (measurable_fst : Measurable (Prod.fst : Vec k × ℝ → Vec k))
  refine ⟨hm, ?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  have he : fresh i ⁻¹' Set.univ.pi s =
      (Set.univ.pi (Function.update s i Set.univ)) ×ˢ s i := by
    ext w
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, fresh]
    constructor
    · intro ha
      refine ⟨fun j => ?_, by simpa using ha i⟩
      by_cases h : j = i
      · subst j; simp
      · simpa [h] using ha j
    · rintro ⟨ha,hb⟩ j
      by_cases h : j = i
      · subst j; simpa
      · simpa [h] using ha j
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), he, Measure.prod_prod, law,
    Measure.pi_pi, ← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ (fun j => gauss (s j)) (mem_univ i)]
  simp only [Function.update_self, measure_univ, mul_one]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

def score (h : ℝ) (G : Lat k → Y) (i : Fin k) :=
  ∫ z, (z i / h) • G (box h z) ∂law k

def meanBox (h : ℝ) (G : Lat k → Y) := ∫ z, G (box h z) ∂law k

def spike (i : Fin k) (a : ℤ) : Lat k := fun j => if j = i then a else 0

omit [NormedSpace ℝ Y] [CompleteSpace Y] in
theorem box_int {G : Lat k → Y} (ha : ∀ x, ‖G x‖ ≤ A) (h : ℝ) :
    Integrable (fun z => G (box h z)) (law k) := by
  have hg : Continuous G := continuous_of_discreteTopology
  exact (integrable_const A).mono' (hg.stronglyMeasurable.comp_measurable (box_meas h)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ha _)

theorem coord_int (i : Fin k) : Integrable (fun z => z i) (law k) :=
  (measurePreserving_eval (fun _ => gauss) i).integrable_comp_of_integrable gauss_int

omit [CompleteSpace Y] in
theorem score_int {G : Lat k → Y} (ha : ∀ x, ‖G x‖ ≤ A) (h : ℝ) (i : Fin k) :
    Integrable (fun z => (z i / h) • G (box h z)) (law k) := by
  have hc := (coord_int i).div_const h
  apply (hc.norm.mul_const A).mono'
    (hc.aestronglyMeasurable.smul (box_int ha h).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun z => by
    change ‖(z i / h) • G (box h z)‖ ≤ ‖z i / h‖ * A
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (ha _) (norm_nonneg _)

theorem coord_error {G : Lat k → Y} (ha : ∀ x, ‖G x‖ ≤ A) (hh : 0 < h)
    (hK : 0 ≤ K) (hl : ∀ a c : Lat k, (∀ j, |(a j : ℝ) - (c j : ℝ)| ≤ 2) →
      ‖G a - G c‖ ≤ K) (i : Fin k) :
    ‖meanBox h (fun a => G (a + spike i 1)) - meanBox h G - score h G i‖ ≤
      (1/h) * (firstMoment*K) := by
  let D := fun z : Vec k => G (box h z + spike i 1) - G (box h z) - (z i / h) • G (box h z)
  have h1 := box_int (G := fun a => G (a + spike i 1)) (fun x => ha _) h
  have h2 := box_int ha h
  have hi : Integrable D (law k) := (h1.sub h2).sub (score_int ha h i)
  have he : meanBox h (fun a => G (a + spike i 1)) - meanBox h G - score h G i =
      ∫ z, D z ∂law k := by
    unfold D meanBox score
    rw [← integral_sub h1 h2]
    exact (integral_sub (h1.sub h2) (score_int ha h i)).symm
  have hp := refresh i
  have hm : (∫ z, D z ∂law k) =
      ∫ z, ∫ x, D (fresh i (z,x)) ∂gauss ∂law k := by
    have hc := hp.integrable_comp_of_integrable hi
    refine Eq.trans ?_ (integral_prod _ hc)
    nth_rw 1 [← hp.map_eq]
    exact integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hi.aestronglyMeasurable)
  rw [he,hm]
  have hb (z : Vec k) :
      ‖∫ x, D (fresh i (z,x)) ∂gauss‖ ≤ (1/h) * (firstMoment*K) := by
    let F := fun x : ℝ => G (box h (fresh i (z,x)))
    have hF : StronglyMeasurable F :=
      (show Continuous G from continuous_of_discreteTopology).stronglyMeasurable.comp_measurable
        ((box_meas h).comp (hp.measurable.comp (measurable_const.prodMk measurable_id)))
    have hd (x t : ℝ) (ht : t ∈ Set.Icc 0 (1/h)) : ‖F (x+t) - F x‖ ≤ K := by
      apply hl
      intro j
      by_cases hj : j = i
      · subst j
        simp only [box, fresh, Function.update_self]
        apply (cell_diff _ _).trans
        rw [mul_add, add_sub_cancel_left, abs_of_nonneg (mul_nonneg hh.le ht.1)]
        linarith [(le_div_iff₀ hh).mp ht.2]
      · simp [box, fresh, hj]
    have hshift (x : ℝ) : G (box h (fresh i (z,x)) + spike i 1) = F (x+1/h) := by
      unfold F
      congr 1
      funext j
      by_cases hj : j = i
      · subst j
        simp [box, spike, fresh, mul_add, hh.ne', Int.floor_add_one]
      · simp [box, spike, fresh, hj]
    have he' (x : ℝ) : D (fresh i (z,x)) = F (x+1/h) - F x - (x/h) • F x := by
      unfold D
      rw [hshift, show fresh i (z,x) i = x by simp [fresh]]
    have hfi : Integrable (fun x => F (x+1/h) - F x) gauss :=
      (integrable_const (2*A)).mono'
        ((hF.comp_measurable (measurable_id.add_const _)).sub hF).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => (norm_sub_le _ _).trans
          (by rw [two_mul]; exact add_le_add (ha _) (ha _)))
    have hsi : Integrable (fun x => (x/h) • F x) gauss := by
      have hc := gauss_int.div_const h
      apply (hc.norm.mul_const A).mono' (hc.aestronglyMeasurable.smul hF.aestronglyMeasurable)
      exact Filter.Eventually.of_forall fun x => by
        change ‖(x/h) • F x‖ ≤ ‖x/h‖ * A
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (ha _) (norm_nonneg _)
    simp_rw [he']
    rw [integral_sub hfi hsi]
    exact scalar_error hF (fun x => ha _) hh hK hd
  simpa using norm_integral_le_of_norm_le
    (integrable_const (μ := law k) ((1/h) * (firstMoment*K))) (Filter.Eventually.of_forall hb)

end SharpMetricCotype
