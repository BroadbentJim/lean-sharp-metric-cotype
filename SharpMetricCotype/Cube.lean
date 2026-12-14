module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-! Sign cube definitions adapted from the earlier Enflo formalisation. -/
noncomputable section
namespace Enflo
open Finset

abbrev Cube (n : ℕ) := Fin n → Bool

/-- The coordinate sign, with `true` representing +1. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

variable {X : Type*} [NormedAddCommGroup X] {n : ℕ}

/-- Uniform probability on the cube gives each atom mass `1 / 2^n`. -/
def cubeLp (p : ℝ) (f : Cube n → X) : ℝ :=
  ((∑ x, ‖f x‖ ^ p) / (2 : ℝ) ^ n) ^ (1 / p)

/-- The family on the left of the cotype inequality uses counting measure. -/
def familyLp (p : ℝ) (v : Fin n → X) : ℝ :=
  (∑ j, ‖v j‖ ^ p) ^ (1 / p)

/-- The same `±v j` is used over ℝ and ℂ. -/
def rademacherSum (v : Fin n → X) (x : Cube n) : X :=
  ∑ j, if x j then v j else -v j

theorem cubeLp_nonneg (p : ℝ) (f : Cube n → X) : 0 ≤ cubeLp p f := by
  unfold cubeLp
  positivity

theorem cubeLp_pow {p : ℝ} (hp : 0 < p) (f : Cube n → X) :
    cubeLp p f ^ p = (∑ x, ‖f x‖ ^ p) / (2 : ℝ) ^ n := by
  unfold cubeLp
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]

end Enflo
