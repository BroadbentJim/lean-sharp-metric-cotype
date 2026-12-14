module

public import SharpMetricCotype.SignTest

@[expose] public section
/-! The one-radius inequality (12), parametrised by inverse radius u.
Centred tests give the same support function on zero-mass measures.
The argument also covers zero weights. -/
noncomputable section
namespace SharpMetricCotype.Lower
open Finset Enflo
open scoped BigOperators
variable {S : Type*} [Fintype S] {d : S → S → ℝ} {u : ℝ} {n : ℕ}

def pair (μ g : S → ℝ) := ∑ x, μ x * g x

def P (d : S → S → ℝ) (u : ℝ) (μ : S → ℝ) :=
  sSup (pair μ '' {g | TestAt d u g})

theorem maximiser (hd : ∀ x y, 0 ≤ d x y) (hu : 0 ≤ u) (μ : S → ℝ) :
    ∃ g, TestAt d u g ∧ pair μ g = P d u μ ∧
      ∀ h, TestAt d u h → pair μ h ≤ P d u μ := by
  let K := {g | TestAt d u g}
  have hc : IsClosed K := by
    unfold K TestAt
    rw [Set.ofPred_and]
    apply IsClosed.inter
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_le (continuous_apply x).abs continuous_const
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le ((continuous_apply x).sub (continuous_apply y)).abs continuous_const
  have hk : IsCompact K := by
    apply IsCompact.of_isClosed_subset
      (isCompact_Icc (a := fun _ : S => -(1/2:ℝ)) (b := fun _ => (1/2:ℝ))) hc
    intro g hg
    exact ⟨fun x => (abs_le.mp (hg.1 x)).1, fun x => (abs_le.mp (hg.1 x)).2⟩
  have hn : K.Nonempty := by
    refine ⟨fun _ => 0, fun _ => by norm_num, fun x y => ?_⟩
    simpa using mul_nonneg hu (hd x y)
  have hf : Continuous (pair μ) := continuous_finsetSum _ fun x _ =>
    continuous_const.mul (continuous_apply x)
  obtain ⟨g,hg,hm⟩ := hk.exists_isMaxOn hn hf.continuousOn
  have hs : IsGreatest (pair μ '' K) (pair μ g) := by
    refine ⟨⟨g,hg,rfl⟩, ?_⟩
    rintro _ ⟨h,hh,rfl⟩
    exact hm hh
  have he : P d u μ = pair μ g := hs.csSup_eq
  exact ⟨g,hg,he.symm,fun h hh => (hm hh).trans_eq he.symm⟩

theorem pair_le (hd : ∀ x y, 0 ≤ d x y) (hu : 0 ≤ u) (μ : S → ℝ)
    {g : S → ℝ} (hg : TestAt d u g) : pair μ g ≤ P d u μ :=
  (maximiser hd hu μ).choose_spec.2.2 g hg

theorem pairing_identity (t : Fin n → ℝ) (g μ : Fin n → S → ℝ) :
    (𝔼 ε : Cube n, pair (rademacherSum μ ε) (combine t g ε)) =
      (∑ i, t i * pair (μ i) (g i)) / Real.pi := by
  have hev (ε : Cube n) (x : S) :
      rademacherSum μ ε x = ∑ i, μ i x * sign (ε i) := by
    rw [rademacherSum, Finset.sum_apply]
    apply sum_congr rfl
    intro i _
    cases ε i <;> simp [sign]
  unfold pair
  simp only [hev, sum_mul, expect_sum_comm, mul_sum, sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro x _
  let a := fun i => t i * g i x
  calc
    _ = μ i x * (𝔼 ε : Cube n, sign (ε i) * test a ε) / Real.pi := by
      rw [mul_expect, expect_div]
      apply expect_congr rfl
      intro ε _
      unfold combine
      dsimp [a]
      ring
    _ = _ := by rw [coefficient]; dsimp [a]; ring

theorem one_radius (hd : ∀ x y, 0 ≤ d x y) (hu : 0 ≤ u)
    {t : Fin n → ℝ} (ht : ∀ i, 0 ≤ t i) (hts : ∑ i, t i ^ 2 = 1)
    (μ : Fin n → S → ℝ) :
    ∑ i, t i * P d (u*t i) (μ i) ≤
      Real.pi * 𝔼 ε, P d u (rademacherSum μ ε) := by
  choose g hg he _ using fun i => maximiser hd (mul_nonneg hu (ht i)) (μ i)
  simp_rw [← he]
  rw [mul_comm Real.pi, ← div_le_iff₀ Real.pi_pos, ← pairing_identity]
  exact expect_le_expect fun ε _ => pair_le hd hu _ (combine_test ht hts hg ε)

end SharpMetricCotype.Lower
