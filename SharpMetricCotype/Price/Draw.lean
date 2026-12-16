import SharpMetricCotype.Basic

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

namespace Face
variable {a p k : ℕ}

/-- One atom pair per unit cell, and p copies of the half-grid. -/
abbrev Draw (a p : ℕ) := (Fin (2*a) × Bool) ⊕ (Fin p × Fin (4*a))
abbrev Draws (a p k : ℕ) := Fin k → Draw a p

def tag : Draw a p → ℝ
  | .inl u => sign u.2
  | .inr _ => 0

def point : Draw a p → ℤ
  | .inl u => if u.2 then a else -(a:ℤ)
  | .inr u => -(a:ℤ) + ((u.2.val+1)/2 : ℕ)

/-- The two endpoints in half-grid units. -/
def edge (b : Bool) : Draw a p → ℤ
  | .inl u => if u.2 then 2*(a:ℤ) else -(2*(a:ℤ))
  | .inr u => -(2*(a:ℤ)) + u.2.val + if b then 1 else 0

lemma point_le (d : Draw a p) : |point d| ≤ (a:ℤ) := by
  rcases d with ⟨i,b⟩|⟨i,j⟩
  · cases b <;> simp [point]
  · simp only [point,abs_le]; omega

lemma gap (b c : Bool) (d : Draw a p) : |edge b d - edge c d| ≤ 1 := by
  cases d <;> cases b <;> cases c <;> simp [edge]

lemma close (b : Bool) (d : Draw a p) : |edge b d - 2 * point d| ≤ 1 := by
  rcases d with ⟨i,c⟩|⟨i,j⟩
  · cases c <;> simp [edge,point]
  · cases b <;> simp [edge,point,abs_le] <;> omega

theorem replace_draw {A : Type} [Fintype A] [Nonempty A] (i : Fin k)
    (f : (Fin k → A) → ℝ) :
    (𝔼 d, f d) = 𝔼 d, 𝔼 u, f (Function.update d i u) := by
  let T : (Fin k → A) × A → (Fin k → A) × A :=
    fun w => (Function.update w.1 i w.2, w.1 i)
  have ht : Function.Involutive T := by intro w; simp [T]
  have h := Fintype.expect_equiv (Equiv.mk T T ht ht)
    (fun w => f w.1) (fun w => f (Function.update w.1 i w.2))
    (fun w => congrArg (fun z => f z.1) (ht w).symm)
  rw [← univ_product_univ, expect_product,expect_product] at h
  simpa only [Fintype.expect_const] using h

lemma card_draw : (Fintype.card (Draw a p) : ℝ) = 4*(a:ℝ)*(p+1) := by
  simp [Draw]; ring

lemma edge_mean (b : Bool) (f : ℤ → ℝ) :
    (𝔼 d : Draw a p, (f (edge b d) - f (edge (!b) d))) =
    (p:ℝ)/(4*a*(p+1)) * sign b * (f (2*a) - f (-(2*a))) := by
  let u (j : ℕ) := f (-(2*(a:ℤ))+j)
  have h : (∑ j : Fin (4*a), (u (j.val+1) - u j.val)) =
      f (2*a) - f (-(2*a)) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => u (j+1) - u j),sum_range_sub]
    simp only [u, Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero,add_zero]
    ring_nf
  have h₁ (j : Fin (4*a)) (i : Fin p) :
      f (edge b (.inr (i,j) : Draw a p)) - f (edge (!b) (.inr (i,j) : Draw a p)) =
        sign b * (u (j.val+1)-u j.val) := by
    cases b <;> simp [edge, sign, u, add_assoc]
  rw [expect_eq_sum_div_card,card_univ,card_draw,Fintype.sum_sum_type]
  have h₀ : (∑ w : Fin (2*a) × Bool, (f (edge b (Sum.inl w : Draw a p)) -
      f (edge (!b) (Sum.inl w : Draw a p)))) = 0 := by simp [edge]
  rw [h₀,zero_add,Fintype.sum_prod_type]
  simp_rw [h₁,← mul_sum,h]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

variable [NeZero a]

instance drawNonempty : Nonempty (Draw a p) :=
  ⟨.inl (⟨0, by have := NeZero.pos a; omega⟩, true)⟩

lemma tag_mean (f : Draw a p → ℝ) (g : Bool → ℝ)
    (hf : ∀ i b, f (Sum.inl (i,b)) = g b) :
    (𝔼 d, tag d * f d) = (g true-g false)/(2*((p:ℝ)+1)) := by
  have ha : 0 < (a:ℝ) := by exact_mod_cast NeZero.pos a
  rw [expect_eq_sum_div_card,card_univ,card_draw,Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  simp [tag,hf,sign]
  field_simp
  ring

end Face

end SharpMetricCotype.Price
