module

public import SharpMetricCotype.Joint

@[expose] public section
noncomputable section
namespace SharpMetricCotype
open MeasureTheory ProbabilityTheory Finset Enflo
open scoped ENNReal BigOperators RealInnerProductSpace

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {k n m : ℕ} {h K A q : ℝ}

variable {b : ℕ}

def masked (h : ℝ) (e : Fin b ↪ Fin k) (σ : Cube b) : Coord k :=
  ∑ j, EuclideanSpace.single (e j) (sign (σ j)/h)

theorem masked_at (e : Fin b ↪ Fin k) (σ : Cube b) (j : Fin b) :
    masked h e σ (e j) = sign (σ j)/h := by
  let L : Coord k →L[ℝ] ℝ := PiLp.proj _ _ (e j)
  change L (∑ a, EuclideanSpace.single (e a) (sign (σ a)/h)) = _
  rw [map_sum, sum_eq_single j]
  · simp [L]
  · intro i _ hij
    simp [L, Ne.symm hij]
  · simp

theorem masked_small (hh : 0 < h) (e : Fin b ↪ Fin k) (σ : Cube b) (i : Fin k) :
    |masked h e σ i| ≤ 1/h := by
  by_cases hi : ∃ j, i = e j
  · obtain ⟨j,rfl⟩ := hi
    rw [masked_at, abs_div, abs_of_pos hh]
    cases σ j <;> simp [sign]
  push Not at hi
  let L : Coord k →L[ℝ] ℝ := PiLp.proj _ _ i
  change |L (∑ a, EuclideanSpace.single (e a) (sign (σ a)/h))| ≤ _
  rw [map_sum, sum_eq_zero]
  · simp [hh.le]
  · intro j _
    simp [L, hi j]

theorem masked_unit (hh : 0 < h) (hb : (b:ℝ) = h^2) (e : Fin b ↪ Fin k) (σ : Cube b) :
    ‖masked h e σ‖ = 1 := by
  have hp : ⟪masked h e σ, masked h e σ⟫ = 1 := by
    conv_lhs => lhs; unfold masked
    rw [sum_inner]
    have he (i : Fin b) :
        ⟪EuclideanSpace.single (e i) (sign (σ i)/h), masked h e σ⟫ = (1/h)^2 := by
      rw [EuclideanSpace.inner_single_left, masked_at]
      cases σ i <;> simp [sign, sq, div_eq_mul_inv]
    simp_rw [he]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hb, div_pow, one_pow,
      mul_one_div_cancel (by positivity : h^2 ≠ 0)]
  rw [real_inner_self_eq_norm_sq] at hp
  nlinarith [norm_nonneg (masked h e σ)]

def LipLat (G : Lat k → Y) (K : ℝ) : Prop :=
  ∀ (a c : Lat k) (r : ℝ), 0 ≤ r → (∀ j, |(a j : ℝ) - (c j : ℝ)| ≤ r) →
    ‖G a - G c‖ ≤ K*r

omit [CompleteSpace Y] in
theorem masked_signed (hh : 0 < h) (hb : (b:ℝ) = h^2) (e : Fin b ↪ Fin k)
    {G : Lat k → Y} (ha : ∀ a, ‖G a‖ ≤ A) (hK : 0 ≤ K) (hl : LipLat G K) (σ : Cube b) :
    ‖rademacherSum (fun j => score h G (e j)) σ‖ ≤ 4*K := by
  let u := masked h e σ
  let F := fun z : Coord k => G (box h z.ofLp)
  have hu : ‖u‖ = 1 := masked_unit hh hb e σ
  have hint : Integrable (fun z => ⟪u,z⟫ • F z) (stdGaussian (Coord k)) := by
    have hd (z : Coord k) : box h z.ofLp = cells (2*h) 0 z := by
      funext i
      simp [box, cells, show 2*h*z i/2 = h*z i by ring]
    unfold F
    simp_rw [hd]
    exact cells_integrable ha 0 (innerSL ℝ u)
  have he : rademacherSum (fun j => score h G (e j)) σ =
      ∫ z : Coord k, ⟪u,z⟫ • F z ∂stdGaussian (Coord k) := by
    rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop) (by rw [map_pi_eq_stdGaussian]; exact hint.aestronglyMeasurable)]
    have hp (z : Vec k) : ⟪u, WithLp.toLp 2 z⟫ • F (WithLp.toLp 2 z) =
        ∑ j, if σ j then (z (e j)/h) • G (box h z) else -((z (e j)/h) • G (box h z)) := by
      unfold u masked
      rw [sum_inner, sum_smul]
      apply sum_congr rfl
      intro j _
      rw [EuclideanSpace.inner_single_left]
      cases σ j <;> simp [sign,F,div_eq_inv_mul]
    simp_rw [hp]
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro j _
      cases σ j <;> simp [score,law,gauss,integral_neg]
    · intro j _
      cases σ j
      · exact (score_int ha h (e j)).neg
      · exact score_int ha h (e j)
  rw [he]
  refine (score_bound u hu F hK (by norm_num : (1:ℝ) ≤ 2) hint ?_).trans (le_of_eq (by ring))
  intro z
  apply hl _ _ _ (by positivity)
  intro i
  apply (cell_diff _ _).trans
  rw [mirror_eq hu]
  have hx : h*z i - h*((z - (2 * ⟪u,z⟫) • u) i) = h * (2 * ⟪u,z⟫) * u i := by
    change h*z i - h*(z i - 2 * ⟪u,z⟫ * u i) = _
    ring
  rw [hx, abs_mul, abs_mul, abs_of_pos hh, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply add_le_add_right
  exact (mul_le_mul_of_nonneg_left (masked_small hh e σ i)
    (by positivity : 0 ≤ h*(2*|⟪u,z⟫|))).trans (le_of_eq (by field_simp))

end SharpMetricCotype
