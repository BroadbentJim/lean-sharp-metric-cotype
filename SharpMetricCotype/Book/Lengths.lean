import SharpMetricCotype.Book.Lift
noncomputable section
open Finset Enflo Real
open scoped BigOperators
namespace SharpMetricCotype.Book
open Endpoint Lower Transport MeasureTheory

variable {X Ω Z W J : Type} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
namespace Model
variable {B : Model X Ω Z W J} {P Q : Field X Ω Z} {u u' a a' m : ℝ} {j : ℕ}

def Translates (B : Model X Ω Z W J) (A : J → ℝ) :=
  ∀ x v I (g : Ω → ℝ), Measurable g → (∀ y, |g y| ≤ 1) →
    |B.law.av (fun y => g (B.move x v I y)) - B.law.av g| ≤ ∑ i ∈ I, A i

variable {A : J → ℝ} {α : ℝ}
lemma diff (ht : B.Translates A) (hm : ∀ i ≤ B.K, B.M i ≤ B.M B.K)
    (hj : j ≤ B.K) (h : B.Good j u P) (x : X) (v : W) (I : Finset J) :
    B.read P (B.next x v) - B.read P x ≤ B.M B.K * B.Δ + u*B.toll (B.tag j) I +
      ∑ i ∈ I, A i := by
  have hl : B.Lip (B.M B.K) P := by
    rcases lt_or_ge j B.K with he|he
    · exact (h.early he).2.1.mono (hm _ hj)
    exact (h.late he).mono (zero_le_one.trans (B.mp _))
  let x' := B.next x v
  let g := fun y => P x y (B.p x)
  let f := fun y => P x' y (B.p x)
  obtain ⟨e,ei,he,he'⟩ := h.comp x v I
  have hc : |B.law.av (fun y => g (B.move x v I y)) - B.law.av f| ≤ u * B.toll (B.tag j) I := by
    rw [← B.law.sub]
    exact (B.law.major ((Ranks.bounded _ ((h.meas x _).comp (B.moved x v I))
      (fun y => h.size x _ _)).sub (Ranks.bounded _ (h.meas x' _) (fun _ => h.size x' _ _))) ei (fun y => he' y (B.p x))).trans he
  have hr : |B.law.av f - B.read P x'| ≤ B.M B.K*B.Δ := by
    rw [read,← B.law.sub]
    exact B.law.bound ((h.meas x' _).sub (h.meas x' _)) (fun y => (hl _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (B.short _ _) (zero_le_one.trans (B.mp _))))
  have htr := ht x v I g (h.meas x _) (fun y => h.size _ _ _)
  change B.read P x' - B.law.av g ≤ _
  linarith only [(abs_le.mp hc).1,(abs_le.mp hr).1,(abs_le.mp htr).2]

lemma split_caps (x : J → ℝ) (u : ℝ) :
    ∃ I : Finset J, u * (∑ i ∈ Iᶜ, x i) + ∑ i ∈ I, A i =
      ∑ i, capped (A i) (x i) u := by
  classical
  let I := univ.filter fun i => A i ≤ u*x i
  refine ⟨I,?_⟩
  rw [add_comm,mul_sum,← sum_add_sum_compl I]
  congr 1
  · exact sum_congr rfl fun i hi => (min_eq_left (mem_filter.mp hi).2).symm
  refine sum_congr rfl fun i hi => (min_eq_right (le_of_not_ge ?_)).symm
  exact fun h => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,h⟩)

def ceiling (A : J → ℝ) : Option (Option J) → ℝ
  | none => 2
  | some none => 2
  | some (some i) => A i
def slope (B : Model X Ω Z W J) (j : ℕ) : Option (Option J) → ℝ
  | none => 2/B.U
  | some none => B.Δ * B.tag j
  | some (some i) => B.Δ * B.D i

lemma caps (ht : B.Translates A) (ha : ∀ i, 0 < A i)
    (hm : ∀ i ≤ B.K, B.M i ≤ B.M B.K) (hj : j ≤ B.K)
    (x : X) (v : W) (u : ℝ) (hu : 1 ≤ u) (f : X → ℝ)
    (hf : ((B.raw j).test u).ok f) :
    f (B.next x v) - f x ≤ B.M B.K * B.Δ +
      ∑ i, capped (ceiling A i) (B.slope j i) u := by
  have hd := B.dp
  have hp : 0 < B.U := zero_lt_one.trans_le B.up
  have hc := B.tag_pos j
  have hm' := zero_lt_one.trans_le (B.mp B.K)
  have hu' := zero_lt_one.trans_le hu
  have h2 := ((B.raw j).test u).bound hf
  have hle : f (B.next x v) - f x ≤ 2 := by
    linarith [(abs_le.mp (h2 x)).1,(abs_le.mp (h2 (B.next x v))).2]
  have hh : 0 ≤ ∑ i, capped (A i) (B.Δ * B.D i) u :=
    sum_nonneg fun i _ => le_min (ha i).le (mul_nonneg hu'.le (mul_nonneg hd.le (B.Dp _).le))
  simp only [Fintype.sum_option,ceiling,slope,capped]
  unfold capped at hh
  by_cases h : B.U ≤ u
  · rw [min_eq_left (show 2 ≤ u*(2/B.U) by field_simp;linarith)]
    have hpos : 0 ≤ min 2 (u * (B.Δ * B.tag j)) := by positivity
    linarith [mul_pos hm' hd]
  have hp' : 0 ≤ min 2 (u * (2/B.U)) := by positivity
  by_cases hu2 : 2 ≤ u * (B.Δ * B.tag j)
  · rw [min_eq_left hu2]; linarith [mul_pos hm' hd]
  rw [min_eq_right (le_of_not_ge hu2)]
  obtain ⟨P,hP,rfl,_⟩ := B.realize hu'.le (lt_of_not_ge h) hf
  obtain ⟨I,hI⟩ := split_caps (A := A) (fun i => B.Δ * B.D i) u
  rw [← mul_sum] at hI
  unfold capped at hI
  have HH := diff ht hm hj hP x v I
  unfold toll at HH
  linarith only [HH,hI,hp']

def capSum (B : Model X Ω Z W J) (A : J → ℝ) (α : ℝ) (j : ℕ) :=
  (1/α) * (B.M B.K*B.Δ) + (2^(1-α)*(2/B.U)^α * scale α +
    (2^(1-α)*(B.Δ*B.tag j)^α * scale α +
    ∑ i, (A i)^(1-α) * (B.Δ*B.D i)^α * scale α))

lemma length_le [Fintype X] (ht : B.Translates A) (ha : ∀ i, 0 < A i)
    (hm : ∀ i ≤ B.K, B.M i ≤ B.M B.K) (hα : 0 < α) (hα' : α < 1)
    (x : X) (v : W) (j : ℕ) :
    (B.tower j).level α (delta (B.next x v) - delta x) ≤ B.capSum A α j := by
  have hd := B.dp
  have hp : 0 < B.U := zero_lt_one.trans_le B.up
  refine le_trans (Profile.near hα hα' (U := ceiling A) (V := B.slope (min j B.K))
    ?_ ?_ (caps ht ha hm (min_le_right _ _) x v)) ?_
  rotate_left 2
  · have e : B.tag (min j B.K) = B.tag j := by simp [tag]
    simp [capCost,capSum,Fintype.sum_option,ceiling,slope,e,add_left_comm]
  · rintro (_|(_|i)) <;> simp [ceiling,ha]
  rintro (_|(_|i)) <;> simp only [slope]
  · exact div_pos (by norm_num) hp
  · exact mul_pos hd (B.tag_pos _)
  exact mul_pos hd (B.Dp _)

end Model

end SharpMetricCotype.Book
