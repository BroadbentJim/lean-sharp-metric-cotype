import SharpMetricCotype.Endpoint.Covariance

/-! Tensorisation preserves the scalar variance and Hellinger estimates. -/
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

open Observation
variable {I A Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]

namespace Observation
variable (B : Observation A Ω)

def tensor (I : Type) [Fintype I] [DecidableEq I] : Observation (I → A) (I → Ω) where
  root x w := ∏ i, B.root (x i) (w i)
  pos x w := prod_nonneg fun _ _ => B.pos _ _
  unit x := by
    simp only [← prod_pow,← Fintype.prod_sum (κ := fun _ : I => Ω)
      (fun i w => B.root (x i) w ^ 2),B.unit,prod_const_one]

lemma affinity_tensor (x y : I → A) :
    (B.tensor I).affinity x y = ∏ i, B.affinity (x i) (y i) := by
  simp only [affinity,tensor,← prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : I => Ω)
    (fun i w => B.root (x i) w * B.root (y i) w)).symm

lemma affinity_interval (x y : A) : B.affinity x y ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨sum_nonneg fun w _ => mul_nonneg (B.pos _ _) (B.pos _ _),?_⟩
  simpa only [affinity,one,mul_one] using schwarz (B.root x) (B.root y)

lemma hellinger (x y : A) :
    size (B.root x - B.root y) ^ 2 = 2 * (1 - B.affinity x y) := by
  rw [size_sq]
  calc
    _ = (∑ w, B.root x w ^ 2) + (∑ w, B.root y w ^ 2) - 2 * B.affinity x y := by
      simp only [affinity,mul_sum,← sum_add_distrib,← sum_sub_distrib,Pi.sub_apply]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [unit,unit];ring

lemma tensor_dist (x y : I → A) :
    size ((B.tensor I).root x - (B.tensor I).root y)^2 ≤
      ∑ i, size (B.root (x i) - B.root (y i))^2 := by
  classical
  simp_rw [hellinger,affinity_tensor,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let f := fun i => B.affinity (x i) (y i)
  suffices ∀ s : Finset I, 1 - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (1-f i) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    have h : ∏ j ∈ s, f j ≤ 1 :=
      prod_le_one₀ (fun j _ => (B.affinity_interval _ _).1) fun j _ => (B.affinity_interval _ _).2
    have hg : f i ≤ 1 := (B.affinity_interval _ _).2
    nlinarith only [ih,mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr h)]

lemma two_coords (x : I → A) (i j : I) (f g : Ω → ℝ) (h : i ≠ j) :
    (∑ w : I → Ω, f (w i) * g (w j) * (B.tensor I).root x w^2) =
      (∑ w, f w * B.root (x i) w^2) * (∑ w, g w * B.root (x j) w^2) := by
  classical
  let F (l : I) (w : Ω) := (if l = i then f w else 1) *
    (if l = j then g w else 1) * B.root (x l) w ^ 2
  have ht (l : I) : ∑ w, F l w =
      (if l = i then ∑ w, f w * B.root (x i) w ^ 2 else 1) *
      (if l = j then ∑ w, g w * B.root (x j) w ^ 2 else 1) := by
    by_cases hl : l = i
    · subst l; simp [F,h]
    by_cases hm : l = j
    · subst l; simp [F,Ne.symm h]
    simp [F,hl,hm,unit]
  have H := (Fintype.prod_sum (κ := fun _ : I => Ω) F).symm
  simp only [ht,F,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true,prod_pow] at H
  exact H

lemma one_coord (x : I → A) (i : I) (f : Ω → ℝ) :
    (∑ w : I → Ω, f (w i) * (B.tensor I).root x w^2) =
      ∑ w, f w * B.root (x i) w^2 := by
  classical
  let F (l : I) (w : Ω) := (if l = i then f w else 1) * B.root (x l) w ^ 2
  have ht (l : I) : ∑ w, F l w =
      (if l = i then ∑ w, f w * B.root (x i) w ^ 2 else 1) := by
    by_cases hl : l = i
    · subst l; simp [F]
    simp [F,hl,unit]
  have H := (Fintype.prod_sum (κ := fun _ : I => Ω) F).symm
  simp only [ht,F,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true,prod_pow] at H
  exact H

lemma tensor_covariance {r : ℝ} (p : A → ℝ) (u : Ω → ℝ)
    (h₁ : ∀ x, ∑ w, (u w - p x) * B.root x w^2 = 0)
    (h₂ : ∀ x, ∑ w, (u w - p x)^2 * B.root x w^2 ≤ r^2) :
    Covariance (B.tensor I) (fun x i => p (x i)) (fun w i => u (w i)) r := by
  classical
  intro x v
  let f := fun (i : I) w => (u w - p (x i)) * v i
  let L := fun (i j : I) (w : I → Ω) => f i (w i) * f j (w j) * (B.tensor I).root x w^2
  have h (i : I) : ∑ w, f i w * B.root (x i) w ^ 2 = 0 := by
    simp only [f,mul_right_comm _ (v i),← sum_mul,h₁,zero_mul]
  have hi (i j : I) (hij : i ≠ j) : ∑ w, L i j w = 0 := by
    unfold L
    rw [two_coords B x i j _ _ hij,h,zero_mul]
  have hg (i : I) : ∑ w, L i i w ≤ r^2 * (v i)^2 := by
    unfold L
    simp only [← sq]
    rw [one_coord B x i (fun w => f i w ^ 2)]
    simp only [f,mul_pow,mul_right_comm _ (v i ^ 2),← sum_mul]
    exact mul_le_mul_of_nonneg_right (h₂ _) (sq_nonneg _)
  calc
    _ = ∑ w, ∑ i, ∑ j, L i j w := by
      refine sum_congr rfl fun w _ => ?_
      rw [mul_pow, sq (project _ _ _),project,sum_mul_sum]
      simp only [sum_mul,L,f]
    _ = ∑ i, ∑ j, ∑ w, L i j w := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [sum_eq_single i (fun j _ hj => hi i j (Ne.symm hj)) (by simp)]
      exact hg i

end Observation

end SharpMetricCotype.Endpoint
