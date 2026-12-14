module

public import SharpMetricCotype.Basic

@[expose] public section

/-! Extra coordinates can be ignored without changing either moment. -/
noncomputable section
namespace SharpMetricCotype
open Finset Enflo
open scoped BigOperators

variable {X : Type*} [NormedAddCommGroup X] {n k m : ℕ} [NeZero m]

def front (k : ℕ) {A : Type*} (x : Fin (n+k) → A) : Fin n → A :=
  fun j => x (finSumFinEquiv (Sum.inl j : Fin n ⊕ Fin k))

theorem mean_front {A : Type*} [Fintype A] [Nonempty A] (g : (Fin n → A) → ℝ) :
    (𝔼 x, g (front k x)) = 𝔼 y, g y := by
  let e : (Fin (n+k) → A) ≃ (Fin n → A) × (Fin k → A) :=
    (finSumFinEquiv.symm.arrowCongr (Equiv.refl A)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  calc
    _ = 𝔼 z : (Fin n → A) × (Fin k → A), g z.1 :=
      Fintype.expect_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [← univ_product_univ, expect_product]
      simp

theorem front_cost (q : ℝ) (f : Torus n m → X) (v : Torus (n+k) m) :
    cost q (f ∘ front k) v = cost q f (front k v) :=
  mean_front (k := k) (fun y => ‖f (y + front k v) - f y‖ ^ q)

theorem front_short (q : ℝ) (f : Torus n m → X) :
    short q (f ∘ front k) = short q f := by
  simp only [short, front_cost]
  exact mean_front (k := k) (fun ε => cost q f (step m ε))

theorem front_long {q : ℝ} (hq : 0 < q) (f : Torus n m → X) :
    long q (f ∘ front k) = long q f := by
  let e : Fin n ⊕ Fin k ≃ Fin (n+k) := finSumFinEquiv
  have h₁ (j : Fin n) : front k (axis m (e (.inl j))) = axis m j := by
    funext i
    change axis m (e (.inl j)) (e (.inl i)) = _
    simp only [axis, Pi.single_apply, e.injective.eq_iff, Sum.inl.injEq]
  have h₂ (j : Fin k) : front k (axis m (e (.inr j))) = (0 : Torus n m) := by
    funext i
    change axis m (e (.inr j)) (e (.inl i)) = 0
    simp [axis, e.injective.eq_iff]
  unfold long
  rw [← e.sum_comp (fun j => cost q (f ∘ front k) (axis m j)), Fintype.sum_sum_type]
  have hz : cost q f 0 = 0 := by simp [cost, Real.zero_rpow hq.ne']
  simp only [front_cost, h₁, h₂, hz, sum_const_zero, add_zero]

theorem Admissible.pad {q K : ℝ} {N : ℕ} (h : Admissible X q N m K)
    (hq : 0 < q) (hn : n ≤ N) : Admissible X q n m K := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  intro f
  simpa only [front_long hq, front_short] using h (f ∘ front k)

end SharpMetricCotype
