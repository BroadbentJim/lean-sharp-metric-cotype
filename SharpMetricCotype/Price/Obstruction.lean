import SharpMetricCotype.Price.Results
import SharpMetricCotype.Endpoint.Rounding

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Endpoint

theorem weighted_necessary {n M : ℕ} [NeZero M] {X : Type}
    [NormedAddCommGroup X] {g : Torus n M → X} {q Γ s : ℝ}
    (hq : 2 ≤ q) (hg : 0 ≤ Γ) (hs : 0 ≤ s) (h : Lengths g s)
    (p : (Fin n → Option Bool) → ℝ) (hp : ∀ u, 0 ≤ p u) (ht : ∑ u, p u = 1)
    (hb : long q g ^ (1/q) ≤ Γ * M * (∑ u, p u * cost q g (ternary M u)) ^ (1/q)) :
    (n:ℝ) ^ (1/q) ≤ Γ * M * s := by
  let a := fun u : Fin n → Option Bool => cost q g (ternary M u)
  obtain ⟨v,_,hv⟩ := exists_max_image univ a univ_nonempty
  have hu : ∑ u, p u * a u ≤ a v := by
    calc
      _ ≤ ∑ u, p u * a v := sum_le_sum fun u hmem =>
        mul_le_mul_of_nonneg_left (hv u hmem) (hp u)
      _ = _ := by rw [← sum_mul, ht, one_mul]
  have hq' : 0 < q := by linarith
  apply necessary hq hg hs h (fun _ : Unit => v)
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply Real.rpow_le_rpow (sum_nonneg fun u _ => mul_nonneg (hp u) (cost_nonneg _ _ _))
    _ (by positivity)
  simpa [a] using hu


variable {n M b : ℕ} [NeZero M] [NeZero b] {q D Γ : ℝ}
    {X : Type} [NormedAddCommGroup X]

def edgeCost (q D : ℝ) (n b : ℕ) := D * (n:ℝ)^(1/q) / b

def roundedCost (q D : ℝ) (n b M : ℕ) :=
  (↑(4*b/M+1 : ℕ):ℝ) * edgeCost q D n b

omit [NeZero M] in
theorem cancel_cost (hn : 0 < n) (hD : 0 ≤ D) (hΓ : 0 ≤ Γ)
    (h : (n:ℝ)^(1/q) ≤ Γ * M * roundedCost q D n b M) :
    1 ≤ Γ*D*(4+(M:ℝ)/b) := by
  have hb : 0 < (b:ℝ) := by exact_mod_cast NeZero.pos b
  have ht : (M:ℝ) * (↑(4*b/M+1 : ℕ):ℝ) ≤ 4*b+M := by
    exact_mod_cast (show M * (4*b/M+1) ≤ 4*b+M by
      rw [mul_add,mul_one]
      exact Nat.add_le_add_right (Nat.mul_div_le _ _) _)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (n:ℝ)^(1/q))
  rw [one_mul]
  refine h.trans ?_
  unfold roundedCost edgeCost
  have hi := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ Γ*D)
  field_simp
  linarith only [hi]

def rejects (q D : ℝ) (b : ℕ) (g : Torus n M → X) : Prop :=
  ∀ Γ : ℝ, 0 ≤ Γ → ∀ p : (Fin n → Option Bool) → ℝ,
    (∀ u, 0 ≤ p u) → (∑ u, p u = 1) →
    long q g ^ (1/q) ≤ Γ * M * (∑ u, p u * cost q g (ternary M u)) ^ (1/q) →
    1 ≤ Γ*D*(4+(M:ℝ)/b)

theorem obstruction (hq : 2 ≤ q) (hn : 0 < n) (hD : 0 ≤ D)
    {f : Torus n (4*b) → X} (hf : Lengths f (edgeCost q D n b)) (hM : 2 ∣ M) :
    ∃ g : Torus n M → X, rejects q D b g := by
  have hg := Endpoint.transfer hf hM (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _)
  refine ⟨f ∘ Endpoint.grid (4*b),fun Γ hΓ p hp ht hw => cancel_cost (q:=q) hn hD hΓ ?_⟩
  exact weighted_necessary hq hΓ (by unfold roundedCost edgeCost; positivity) hg p hp ht hw

theorem force (hq : 2 ≤ q) (hn : 0 < n) (hD : 0 ≤ D)
    {f : Torus n (4*b) → X} (hf : Lengths f (edgeCost q D n b)) (hM : 2 ∣ M)
    (hΓ : 0 ≤ Γ) (h : Admissible X q n M (Γ^q)) : 1 ≤ Γ*D*(4+(M:ℝ)/b) := by
  have hg := Endpoint.transfer hf hM (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _)
  apply cancel_cost (q:=q) hn hD hΓ
  apply necessary hq hΓ (by unfold edgeCost; positivity) hg (fun ε : Cube n => fun i => some (ε i))
  have ha (ε : Cube n) : ternary M (fun i => some (ε i)) = step M ε := by
    funext i; cases he : ε i <;> simp [ternary,inc,step,he]
  simp_rw [ha]
  exact (norm_iff (by linarith : 0 < q) hΓ).mp h _

end SharpMetricCotype.Price
