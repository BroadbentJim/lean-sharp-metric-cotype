module

public import SharpMetricCotype.Cube
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Finite probability conventions for the sign version of metric cotype.
The comparison constant in `Admissible` is on the q-th moments. -/
noncomputable section

namespace SharpMetricCotype
open Finset Enflo
open scoped BigOperators

abbrev Torus (n m : ℕ) := Fin n → ZMod m

variable {X : Type*} [NormedAddCommGroup X] {n m : ℕ}

/-- Use exactly the sign cube and the two normalizations of the earlier Enflo project. -/
def HasCotype (X : Type*) [NormedAddCommGroup X] (q C : ℝ) : Prop :=
  ∀ (n : ℕ) (v : Fin n → X), familyLp q v ≤ C * cubeLp q (rademacherSum v)

def step (m : ℕ) (ε : Cube n) : Torus n m := fun i => if ε i then 1 else -1

def axis (m : ℕ) (j : Fin n) : Torus n m :=
  Pi.single j (↑(m / 2) : ZMod m)

variable [NeZero m]

def cost (q : ℝ) (f : Torus n m → X) (v : Torus n m) : ℝ :=
  𝔼 x, ‖f (x + v) - f x‖ ^ q

def short (q : ℝ) (f : Torus n m → X) : ℝ :=
  𝔼 ε : Cube n, cost q f (step m ε)

def long (q : ℝ) (f : Torus n m → X) : ℝ :=
  ∑ j : Fin n, cost q f (axis m j)

def Admissible (X : Type*) [NormedAddCommGroup X] (q : ℝ) (n m : ℕ)
    [NeZero m] (K : ℝ) : Prop :=
  ∀ f : Torus n m → X, long q f ≤ K * (m : ℝ) ^ q * short q f

/-- A family of side lengths of order at most n^(1/2+δ), with one uniform norm constant. -/
def Upper (X : Type*) [NormedAddCommGroup X] (q δ : ℝ) : Prop :=
  ∃ A Γ : ℝ, 0 < A ∧ 0 < Γ ∧ ∀ n : ℕ, 0 < n →
    ∃ (m : ℕ) (_ : NeZero m), 4 ∣ m ∧ (m : ℝ) ≤ A * (n : ℝ) ^ (1/2 + δ) ∧
      ∀ f : Torus n m → X,
        long q f ^ (1/q) ≤ Γ * m * short q f ^ (1/q)

theorem cost_nonneg (q : ℝ) (f : Torus n m → X) (v : Torus n m) : 0 ≤ cost q f v :=
  expect_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _

theorem short_nonneg (q : ℝ) (f : Torus n m → X) : 0 ≤ short q f :=
  expect_nonneg fun _ _ => cost_nonneg _ _ _

theorem Admissible.norm {q K : ℝ} (h : Admissible X q n m K) (hq : 0 < q)
    (hK : 0 ≤ K) (f : Torus n m → X) :
    long q f ^ (1/q) ≤ K ^ (1/q) * m * short q f ^ (1/q) := by
  have hn : 0 ≤ long q f := sum_nonneg fun _ _ => cost_nonneg _ _ _
  have ht := Real.rpow_le_rpow hn (h f) (by positivity : 0 ≤ 1/q)
  rwa [Real.mul_rpow (by positivity) (short_nonneg _ _), Real.mul_rpow hK (by positivity),
    ← Real.rpow_mul (by positivity : 0 ≤ (m : ℝ)), mul_one_div_cancel hq.ne',
    Real.rpow_one] at ht

theorem HasCotype.moment {q C : ℝ} (h : HasCotype X q C) (hq : 0 < q)
    (hC : 0 ≤ C) (v : Fin n → X) :
    ∑ j, ‖v j‖ ^ q ≤ C ^ q * 𝔼 ε, ‖rademacherSum v ε‖ ^ q := by
  have hh := Real.rpow_le_rpow (show 0 ≤ familyLp q v by unfold familyLp; positivity)
    (h n v) hq.le
  unfold familyLp at hh
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq.ne', Real.rpow_one,
    Real.mul_rpow hC (cubeLp_nonneg _ _), cubeLp_pow hq] at hh
  simpa [expect_eq_sum_div_card, Cube, Fintype.card_fun] using hh

theorem mean_shift {A : Type*} [Fintype A] [AddCommGroup A] (a : A) (g : A → ℝ) :
    (𝔼 x, g (x + a)) = 𝔼 x, g x :=
  Fintype.expect_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

end SharpMetricCotype
