module

public import SharpMetricCotype.Larger

@[expose] public section

/-!
# The square-root exponent in metric cotype

Theorem 1 of the accompanying paper, stated using only ordinary finite
sums and uniform expectations. Read `theorem1` first. The result
`one_side` then gives a common admissible side of the stated order.

* Every `𝔼` is a probability average. The sum over coordinates is unnormalised.
* A sign is a Boolean, with true for +1 and false for -1.
* `[NeZero m]` means that the natural number m is positive.
  The half-turn uses natural number division before coercion into ZMod m.
* A depends only on δ. Γ may depend on q, C and δ. Neither constant
  depends on the space, dimension, side or map.
* Theorem 2 (the lower bound) is a paper result only.
-/

open scoped BigOperators
namespace SharpMetricCotype
universe u

/-- Theorem 1. The sign-step inequality holds at every sufficiently large
multiple of four, uniformly over Banach spaces of Rademacher cotype q. -/
theorem theorem1 {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧
    ∀ q C : ℝ, 2 ≤ q → 0 ≤ C →
    ∃ Γ : ℝ, 0 < Γ ∧
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      (∀ (r : ℕ) (v : Fin r → X),
        (∑ j, ‖v j‖ ^ q) ^ (1 / q) ≤
          C * (𝔼 σ : Fin r → Bool, ‖∑ j, if σ j then v j else -v j‖ ^ q) ^ (1 / q)) →
      ∀ (n m : ℕ) [NeZero m], 0 < n → 4 ∣ m →
        A * (n : ℝ) ^ (1 / 2 + δ) ≤ (m : ℝ) →
        ∀ f : (Fin n → ZMod m) → X,
          (∑ j : Fin n, 𝔼 x, ‖f (x + Pi.single j ((m / 2 : ℕ) : ZMod m)) - f x‖ ^ q) ^ (1 / q) ≤
          Γ * m * (𝔼 ε : Fin n → Bool, 𝔼 x,
            ‖f (x + (fun j => if ε j then 1 else -1)) - f x‖ ^ q) ^ (1 / q) := by
  obtain ⟨A, hA, h⟩ := uniform_threshold.{u} hδ
  refine ⟨A, hA, ?_⟩
  intro q C hq hC
  obtain ⟨Γ, hΓ, hu⟩ := h q C hq hC
  refine ⟨Γ, hΓ, ?_⟩
  intro X _ _ _ hc
  have he : HasCotype X q C := by
    intro r v
    simpa [Enflo.familyLp, Enflo.cubeLp, Enflo.rademacherSum, Enflo.Cube,
      Finset.expect_eq_sum_div_card, Fintype.card_fun] using hc r v
  exact hu X he

/-- Consequence with the opposite inequality on the side length.
For each dimension choose a single m, independently of the target space. -/
theorem one_side {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧
    ∀ q C : ℝ, 2 ≤ q → 0 ≤ C →
    ∃ Γ : ℝ, 0 < Γ ∧
    ∀ n : ℕ, 0 < n →
    ∃ (m : ℕ) (_ : NeZero m), 4 ∣ m ∧ (m : ℝ) ≤ B * (n : ℝ) ^ (1 / 2 + δ) ∧
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      (∀ (r : ℕ) (v : Fin r → X),
        (∑ j, ‖v j‖ ^ q) ^ (1 / q) ≤
          C * (𝔼 σ : Fin r → Bool, ‖∑ j, if σ j then v j else -v j‖ ^ q) ^ (1 / q)) →
      ∀ f : (Fin n → ZMod m) → X,
        (∑ j : Fin n, 𝔼 x, ‖f (x + Pi.single j ((m / 2 : ℕ) : ZMod m)) - f x‖ ^ q) ^ (1 / q) ≤
        Γ * m * (𝔼 ε : Fin n → Bool, 𝔼 x,
          ‖f (x + (fun j => if ε j then 1 else -1)) - f x‖ ^ q) ^ (1 / q) := by
  obtain ⟨A, hA, h⟩ := theorem1.{u} hδ
  refine ⟨A + 4, by positivity, ?_⟩
  intro q C hq hC
  obtain ⟨Γ, hΓ, hu⟩ := h q C hq hC
  refine ⟨Γ, hΓ, ?_⟩
  intro n hn
  let r := (n : ℝ) ^ (1 / 2 + δ)
  have hr : 1 ≤ r := Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  have hr' : 0 < r := by linarith
  let a := A * r / 4
  have ha : 0 < a := by unfold a; positivity
  let m := 4 * ⌈a⌉₊
  have hm : (m : ℝ) = 4 * (⌈a⌉₊ : ℝ) := by simp [m]
  have hlo : A * r ≤ (m : ℝ) := by
    rw [hm]
    linarith only [Nat.le_ceil a, show a = A * r / 4 from rfl]
  have hhi : (m : ℝ) ≤ (A + 4) * r := by
    rw [hm]
    linarith only [hr, Nat.ceil_lt_add_one ha.le, show a = A * r / 4 from rfl]
  have hm' : 0 < (m : ℝ) := lt_of_lt_of_le (by positivity) hlo
  let : NeZero m := ⟨(show 0 < m by exact_mod_cast hm').ne'⟩
  have h4 : 4 ∣ m := dvd_mul_right 4 _
  refine ⟨m, inferInstance, h4, hhi, ?_⟩
  intro X _ _ _ hc
  exact hu X hc n m hn h4 hlo

end SharpMetricCotype
