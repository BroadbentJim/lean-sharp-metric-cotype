import SharpMetricCotype.Price.Array
import SharpMetricCotype.Price.Bounds

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

variable {X : Type*} [NormedAddCommGroup X] {p k n d m s : ℕ}
    [NeZero m] {q C Γ : ℝ}

theorem of_root (hq : 0 < q) (hΓ : 0 ≤ Γ)
    (h : ∀ f : Torus n m → X, long q f ^ (1/q) ≤ Γ * m * short q f ^ (1/q)) :
    Admissible X q n m (Γ^q) := by
  intro f
  have hl : 0 ≤ long q f := sum_nonneg fun _ _ => cost_nonneg _ _ _
  have hs := short_nonneg q f
  have ht := Real.rpow_le_rpow (by positivity) (h f) hq.le
  rwa [← Real.rpow_mul hl,Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hΓ (by positivity),← Real.rpow_mul hs,one_div_mul_cancel hq.ne',
    Real.rpow_one, Real.rpow_one] at ht

theorem weaken (hq : 0 < q) (hΓ : 0 ≤ Γ) (h : Admissible X q n m (Γ^q)) (hle : Γ ≤ C) :
    Admissible X q n m (C^q) := fun f =>
  (h f).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hΓ hle hq.le) (by positivity)) (short_nonneg q f))

theorem root_prod (hq : 0 < q) {u v t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : 0 ≤ t) (h : t ≤ u^q*v) : t^(1/q) ≤ u*v^(1/q) := by
  refine (Real.rpow_le_rpow ht h (by positivity : 0 ≤ 1/q)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) hv,← Real.rpow_mul hu,mul_one_div_cancel hq.ne',
    Real.rpow_one]

variable [NormedSpace ℝ X] [CompleteSpace X] [NeZero s]

theorem block_step (hq : 1 ≤ q) (hm : 2 ∣ m) (hs : 4 ∣ s) (hp : 0 < p)
    (hC : 0 ≤ C) (hc : HasCotype X q C) (hΓ : 0 ≤ Γ)
    (h : Admissible X q d m (Γ^q)) :
    Admissible X q (k*d) (m*s) ((loss C p k s * Γ + (↑(k*d):ℝ)^(1/q)/m)^q) := by
  have hq' : 0 < q := by linarith
  have hL : 0 ≤ loss C p k s := by unfold loss; positivity
  apply of_root hq' (by positivity)
  intro f
  obtain ⟨g,he,hs'⟩ := smoothing (k:=k) hq hp hs hC hc f
  have hf := short_nonneg q f
  let U (i : Fin k) := 𝔼 ε : Cube d, cost q (g i) (block m s i d (step m ε))
  have hi (i : Fin k) :
      (∑ j : Fin d, cost q (g i) (axis (m*s) (finProdFinEquiv (i,j)))) ≤
        Γ^q * (m:ℝ)^q * U i := by
    have hh := h.pull (g i) (block m s i d)
    simp_rw [block_axis hm] at hh
    exact hh
  have hmid := sum_le_sum (s:=univ) fun i _ => hi i
  rw [← mul_sum] at hmid
  have ht := hmid.trans (mul_le_mul_of_nonneg_left hs' (by positivity))
  rw [← mul_assoc,← Real.mul_rpow hΓ (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)] at ht

  have hum := root_prod hq' (by positivity) hf
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => cost_nonneg _ _ _) ht
  have ha := mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) fun i _ => he i)
    (Nat.cast_nonneg d : 0 ≤ (d:ℝ))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ha
  have hae : (d:ℝ) * ∑ i, err q f (g i) ≤
      ((↑(k*d):ℝ)^(1/q) * (s/2:ℝ))^q * short q f := by
    rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul (by positivity),
      one_div_mul_cancel hq'.ne', Real.rpow_one, Nat.cast_mul]
    exact ha.trans_eq (by ring)
  have he' := root_prod hq' (by positivity) hf (mul_nonneg (by positivity)
    (sum_nonneg fun i _ => expect_nonneg fun x _ => Real.rpow_nonneg (norm_nonneg _) _)) hae
  refine (split_long hq f g).trans ((add_le_add hum
    (mul_le_mul_of_nonneg_left he' (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_)
  rw [Nat.cast_mul m]
  have hm' : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  field_simp

end SharpMetricCotype.Price
