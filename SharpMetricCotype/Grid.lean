module

public import SharpMetricCotype.Basic

@[expose] public section

/-! Restrict a torus map to a smaller grid, with a uniform translate of that grid. -/
noncomputable section
namespace SharpMetricCotype
open Finset Enflo
open scoped BigOperators

variable {X : Type*} [NormedAddCommGroup X] {n m M d k s : ℕ} {q K : ℝ}

def stride (m s : ℕ) : ZMod m →+ ZMod (m*s) :=
  ZMod.lift m ⟨(AddMonoidHom.mulRight (s : ZMod (m*s))).comp (Int.castAddHom _), by
    change ((m : ℤ) : ZMod (m*s)) * s = 0
    rw [Int.cast_natCast, ← Nat.cast_mul, ZMod.natCast_self]⟩

@[simp] theorem stride_nat (a : ℕ) :
    stride m s a = ((a*s : ℕ) : ZMod (m*s)) := by
  rw [← Int.cast_natCast, stride, ZMod.lift_coe]
  change ((a : ℤ) : ZMod (m*s)) * s = _
  rw [Int.cast_natCast, Nat.cast_mul]

def block (m s : ℕ) (i : Fin k) (d : ℕ) : Torus d m →+ Torus (k*d) (m*s) where
  toFun z j := if (finProdFinEquiv.symm j).1 = i then
    stride m s (z (finProdFinEquiv.symm j).2) else 0
  map_zero' := by ext; simp
  map_add' x y := by ext; simp; split <;> simp

@[simp] theorem block_apply (i a : Fin k) (b : Fin d) (z : Torus d m) :
    block m s i d z (finProdFinEquiv (a,b)) =
      if a = i then stride m s (z b) else 0 := by
  let e : Fin k × Fin d ≃ Fin (k*d) := finProdFinEquiv
  change (if (e.symm (e (a,b))).1 = i then stride m s (z (e.symm (e (a,b))).2) else 0) = _
  rw [e.symm_apply_apply]

theorem block_axis (hm : 2 ∣ m) (i : Fin k) (j : Fin d) :
    block m s i d (axis m j) = axis (m*s) (finProdFinEquiv (i,j)) := by
  have ht : m / 2 * s = m * s / 2 := by
    rw [Nat.mul_comm m, Nat.mul_div_assoc s hm, Nat.mul_comm]
  funext l
  obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv (m := k) (n := d)).surjective l
  rw [block_apply]
  by_cases ha : a = i
  · subst a
    by_cases hb : b = j <;> simp [axis, hb, ht]
  · simp [axis, ha]

variable [NeZero m] [NeZero M]

theorem mean_pull_cost (f : Torus n M → X) (h : Torus d m →+ Torus n M)
    (v : Torus d m) :
    (𝔼 x, cost q (fun z => f (x + h z)) v) = cost q f (h v) := by
  unfold cost
  rw [expect_comm]
  simp only [map_add, ← add_assoc]
  have he (z : Torus d m) :
      (𝔼 x, ‖f (x + h z + h v) - f (x + h z)‖ ^ q) = cost q f (h v) :=
    mean_shift (h z) (fun y => ‖f (y + h v) - f y‖ ^ q)
  simp_rw [he]
  exact Fintype.expect_const _

theorem Admissible.pull (a : Admissible X q d m K)
    (f : Torus n M → X) (h : Torus d m →+ Torus n M) :
    (∑ j, cost q f (h (axis m j))) ≤
      K * (m : ℝ) ^ q * 𝔼 ε, cost q f (h (step m (ε : Cube d))) := by
  have ht : (𝔼 x, long q (fun z => f (x + h z))) ≤
      𝔼 x, K * (m : ℝ) ^ q * short q (fun z => f (x + h z)) :=
    expect_le_expect fun x _ => a _
  unfold long short at ht
  rw [expect_sum_comm, ← mul_expect, expect_comm] at ht
  simp_rw [mean_pull_cost] at ht
  exact ht

end SharpMetricCotype
