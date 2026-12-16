import SharpMetricCotype.Extract

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

variable {I A X : Type*} [Fintype I] [Fintype A] [NormedAddCommGroup X]
    {q : ℝ}

def size (q : ℝ) (f : I → A → X) := (∑ i, 𝔼 x, ‖f i x‖^q)^(1/q)

theorem size_add (hq : 1 ≤ q) (f g : I → A → X) :
    size q (f+g) ≤ size q f + size q g := by
  have hq' : 0 < q := by linarith
  let r := ENNReal.ofReal q
  have hr : r.toReal = q := ENNReal.toReal_ofReal hq'.le
  let _ : Fact (1 ≤ r) := ⟨by simpa [r] using (ENNReal.ofReal_le_ofReal hq)⟩
  let V (u : I → A → X) : PiLp r (fun _ : I × A => X) :=
    WithLp.toLp _ fun z => u z.1 z.2
  have he (u : I → A → X) :
      size q u = ‖V u‖ / (Fintype.card A:ℝ)^(1/q) := by
    rw [PiLp.norm_eq_sum (hr.symm ▸ hq' : 0 < r.toReal),hr,Fintype.sum_prod_type]
    simp only [size,expect_eq_sum_div_card,card_univ,← sum_div,V]
    rw [Real.div_rpow (by positivity) (by positivity)]
  rw [he,he,he,← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le (V f) (V g)) (by positivity)

theorem size_three (hq : 1 ≤ q) (f g h : I → A → X) :
    size q (f+g+h) ≤ size q f + size q g + size q h :=
  (size_add hq _ _).trans (add_le_add_left (size_add hq _ _) _)

variable {k d m s : ℕ} [NeZero m] [NeZero s]

theorem split_long (hq : 1 ≤ q)
    (f : Torus (k*d) (m*s) → X) (g : Fin k → Torus (k*d) (m*s) → X) :
    long q f ^ (1/q) ≤
      (∑ i, ∑ j : Fin d, cost q (g i) (axis (m*s) (finProdFinEquiv (i,j))))^(1/q) +
      2 * ((d:ℝ) * ∑ i, err q f (g i))^(1/q) := by
  let v (t : Fin k × Fin d) := axis (m*s) (finProdFinEquiv t)
  let u (t : Fin k × Fin d) (x : Torus (k*d) (m*s)) := f (x+v t) - g t.1 (x+v t)
  let w (t : Fin k × Fin d) (x : Torus (k*d) (m*s)) := g t.1 (x+v t) - g t.1 x
  let z (t : Fin k × Fin d) (x : Torus (k*d) (m*s)) := g t.1 x - f x
  have he (t : Fin k × Fin d) : (𝔼 x, ‖u t x‖^q) = err q f (g t.1) :=
    mean_shift (v t) (fun x => ‖f x - g t.1 x‖^q)
  have hz (t : Fin k × Fin d) : (𝔼 x, ‖z t x‖^q) = err q f (g t.1) := by
    unfold err z; simp_rw [norm_sub_rev (g t.1 _) (f _)]
  have ht : u+w+z = fun t x => f (x+v t) - f x := by
    ext t x; simp [u,w,z]
  have h := size_three hq u w z
  rw [ht] at h
  unfold size at h
  simp_rw [he,hz] at h
  unfold long
  rw [← finProdFinEquiv.sum_comp (fun j => cost q f (axis (m*s) j))]
  simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_sum] at h
  rw [Fintype.sum_prod_type,two_mul,add_left_comm,← add_assoc]
  exact h

end SharpMetricCotype.Price
