import SharpMetricCotype.Price.Tests

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Book Endpoint Lower MeasureTheory Noise
namespace Projected
variable {X Ω Z W J I : Type} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    [Fintype I] {A u L τ : ℝ} {j k : ℕ}
    {B : Model X Ω Z W J} {e : Z → I → ℝ} {R : Channel A}
    {P : Field X Ω (I → R.Z)}
open Book.Model Transport
variable {t : Fin k → ℝ} {F : Fin k → Field X Ω (I → R.Z)}
variable (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i^2 = 1)
variable (hf : ∀ i, Good B e R j (u*t i) (F i))
section
include ht hs hf
lemma combined_close (σ : Cube k) : Close B ((j+1:ℝ)*u) (blend t F σ) := by
  intro x v I
  choose g hi hg hd using fun i => (hf i).close x v I
  refine ⟨fun y => ∑ i, t i * g i y,
    integrable_finsetSum _ (fun i _ => (hi i).const_mul _),?_,fun y z => (mix_diff ht hs
    (fun i => (hf i).bound x (B.move x v I y) z)
    (fun i => (hf i).bound (B.next x v) y z) σ).trans
      (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hd i y z) (ht i))⟩
  rw [B.law.sum univ (fun i y => t i*g i y)]
  simp_rw [B.law.mul]
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg i) (ht i)).trans_eq ?_
  simp only [show ∀ i, t i * (((j+1:ℝ)*(u*t i)) * B.toll B.η I) =
      t i^2 * (((j+1:ℝ)*u) * B.toll B.η I) from fun _ => by ring,← sum_mul,hs,one_mul]

lemma combine (σ : Cube k) : Basic B R j u (blend t F σ) := by
  refine ⟨?_,fun x y z => mix_size hs (fun i => (hf i).bound x y z) σ,
    combined_close ht hs hf σ,?_⟩
  · intro x
    have hm (i : Fin k) := (hf i).meas x
    change Measurable (fun z : Ω × (I → R.Z) => mix t (fun i => Function.uncurry (F i x) z) σ)
    unfold mix test factor
    fun_prop
  intro x y z w d hd hw
  refine (mix_diff ht hs (fun i => (hf i).bound x y z)
    (fun i => (hf i).bound x y w) σ).trans ?_
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    ((hf i).lip x y z w d hd hw) (ht i)).trans_eq ?_
  simp only [show ∀ i, t i * (u*t i * d) =
      t i^2 * (u * d) from fun _ => by ring,← sum_mul,hs,one_mul]

omit ht in
lemma unionLive (hj : j < B.K) :
    ∃ C : Finset X, (C.card : ℝ) ≤ u^2 ∧ (∀ i, Live B C (F i)) ∧
      ∀ σ, Live B C (blend t F σ) := by
  classical
  choose c hc hl using fun i => ((hf i).early hj).1
  let C := univ.biUnion c
  have live (i : Fin k) : Live B C (F i) := by
    intro x y h
    apply hl i
    rintro ⟨a,ha,hh⟩
    exact h ⟨a,mem_biUnion.mpr ⟨i,mem_univ _,ha⟩,hh⟩
  refine ⟨C,?_,live,?_⟩
  · calc
      _ ≤ ∑ i, ((c i).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ i, (u*t i)^2 := sum_le_sum fun i _ => hc i
      _ = _ := by simp only [mul_pow,← mul_sum,hs,mul_one]
  intro σ x y h z
  simp [blend,mix,live _ x y h z,test,factor]


end

lemma lift_core (B : Model X Ω Z W J) (e : Z → I → ℝ) (R : Channel A) {H : Profile X} {b s : ℝ} (hu : 0 < u)
    (full : B.U ≤ u → ∀ g, (∀ x, |g x| ≤ 1) → (H.test u).ok g)
    (step : 1 ≤ u → u < B.U → ∀ (k : ℕ) (t : Fin k → ℝ), (∀ i, 0 ≤ t i) →
      ∑ i, t i^2 = 1 → ∀ F : Fin k → Field X Ω (I → R.Z),
        (∀ i, Good B e R j (u*t i) (F i)) → (∀ i, u*t i < 1 → F i = 0) →
        ∃ L : Field X Ω (I → R.Z) →ₗ[ℝ] (X → ℝ), (∀ σ, (H.test u).ok (L (blend t F σ))) ∧
          ∀ i, ∃ err, ((B.raw B.K).test (u*t i*s)).ok err ∧
            ∀ x, out B e R (F i) x - L (F i) x = b * err x) :
    Profile.Lift (raw B e R j) H (B.raw B.K) liftCost b s u := by
  intro k t ht hs f hf
  have ut (i : Fin k) : u*t i ≤ u := mul_le_of_le_one_right hu.le (t_le hs i)
  by_cases h : B.U ≤ u
  · exact scalar _ _ _ _ hs f (fun i => ((raw B e R j).test _).bound (hf i)) (full h)
  rcases lt_or_ge u 1 with hl|hl
  · refine ⟨0,fun _ => (H.test u).zero,fun i => ⟨0,((B.raw B.K).test _).zero,?_⟩⟩
    intro x
    rw [(raw B e R j).off ((ut i).trans_lt hl) (hf i)]
    simp [coeff]
  choose F hg he hz using fun i => realize B e R (mul_nonneg hu.le (ht i))
    ((ut i).trans_lt (lt_of_not_ge h)) (hf i)
  obtain ⟨L,hL,hR⟩ := step hl (lt_of_not_ge h) k t ht hs F hg hz
  refine ⟨fun σ => L (blend t F σ),hL,?_⟩
  intro i
  obtain ⟨e,he',h'⟩ := hR i
  rw [← mul_assoc]
  refine ⟨e,he',fun x => ?_⟩
  rw [he i,blend_coeff,← mul_sub,h']
  ring


theorem terminal (hj : B.K ≤ j) (hu : 0 < u) :
    Profile.Lift (raw B e R j) (raw B e R j) (B.raw B.K) liftCost 0 1 u := by
  refine lift_core B e R hu (fun h g hg => Or.inr ⟨B.up.trans h,Or.inl ⟨h,hg⟩⟩) ?_
  intro h _ k t ht hs F hf _
  refine ⟨out B e R,?_,fun i => ⟨0,((B.raw B.K).test _).zero,fun x => ?_⟩⟩
  · intro σ
    exact Or.inr ⟨h,Or.inr ⟨blend t F σ,⟨combine ht hs hf σ,fun hj' =>
      False.elim (hj'.not_ge hj)⟩,rfl⟩⟩
  simp
end Projected

end SharpMetricCotype.Price
