module

public import SharpMetricCotype.Paths
public import SharpMetricCotype.Padding
public import SharpMetricCotype.Block
public import SharpMetricCotype.Scale

@[expose] public section

/-! Reduction of the upper scale theorem to the two local smoothing estimates. -/
noncomputable section
namespace SharpMetricCotype

variable {X : Type*} [NormedAddCommGroup X] {q B δ : ℝ} {p t : ℕ}

/-- The analytic input for p rounds. The constant B must be independent of
t, j and the input map. Only the strides actually used are required. -/
def Smoothing (X : Type*) [NormedAddCommGroup X] (q : ℝ) (p : ℕ) (B : ℝ) : Prop :=
  ∀ (t : ℕ) (_ : 2 ≤ t) (_ : 2 ∣ t) (j : ℕ), j < p →
    ∀ [NeZero (side p t j)] [NeZero (jump p t)]
      (f : Torus (blocks p t * blocks p t ^ j) (side p t j * jump p t) → X),
      ∃ g, BlockBounds q B (blocks p t) (blocks p t ^ j) (side p t j) (jump p t) f g

theorem iterate (hq : 2 ≤ q) (hB : 1 ≤ B) (hs : Smoothing X q p B)
    (ht : 2 ≤ t) (he : 2 ∣ t) (j : ℕ) (hj : j ≤ p) : ∀ [NeZero (side p t j)],
    Admissible X q (blocks p t ^ j) (side p t j) (((3:ℝ)^q * (3*B))^j) := by
  induction j with
  | zero =>
    intro inst
    rw [pow_zero, pow_zero]
    exact base (by linarith) (dvd_trans (by decide : 2 ∣ 4) (side_four p t 0))
  | succ j ih =>
    have : NeZero (side p t j) := ⟨(side_pos (by omega : 0 < t) p j).ne'⟩
    have : NeZero (jump p t) := by
      have ht0 : 0 < t := by omega
      unfold jump width
      exact ⟨by positivity⟩
    have hK : 1 ≤ ((3:ℝ)^q * (3*B))^j :=
      one_le_pow₀ (one_le_mul_of_one_le_of_one_le
        (Real.one_le_rpow (by norm_num) (by linarith)) (by linarith))
    rw [side_succ, pow_succ', pow_succ']
    intro inst
    exact Admissible.block_step (k := blocks p t) (s := jump p t) (by linarith : 0 ≤ q)
      (dvd_trans (by decide : 2 ∣ 4) (side_four p t j)) hK
      (by linarith : 0 ≤ B) (ih (by omega)) (hs t ht he j hj)

/-- The end-to-end reduction, in norm form and with the original exponent.
This theorem is conditional on constructing the block smoothings. -/
theorem upper_of_smoothing (hq : 2 ≤ q) (hδ : 0 < δ)
    (hs : ∀ p : ℕ, 0 < p → ∃ B : ℝ, 1 ≤ B ∧ Smoothing X q p B) :
    Upper X q δ := by
  obtain ⟨p, hp, A, hA, hchoose⟩ := choose_scale hδ
  obtain ⟨B, hB, hsm⟩ := hs p hp
  have hq0 : 0 < q := by linarith
  have hB0 : 0 < B := by linarith
  let K := ((3:ℝ)^q * (3*B))^p
  have hK : 0 < K := by unfold K; positivity
  refine ⟨A, K^(1/q), hA, by positivity, ?_⟩
  intro n hn
  obtain ⟨t, ht, he, hn', hm⟩ := hchoose n hn
  have : NeZero (side p t p) := ⟨(side_pos (by omega : 0 < t) p p).ne'⟩
  refine ⟨side p t p, inferInstance, side_four _ _ _, hm, ?_⟩
  exact ((iterate hq hB hsm ht he p le_rfl).pad hq0 hn').norm hq0 hK.le

end SharpMetricCotype
