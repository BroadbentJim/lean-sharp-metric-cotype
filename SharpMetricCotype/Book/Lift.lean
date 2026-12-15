import SharpMetricCotype.Book.Passage
noncomputable section
open Finset Enflo Real
open scoped BigOperators
namespace SharpMetricCotype.Book
open Endpoint Lower Transport MeasureTheory

variable {X Ω Z W J : Type} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
namespace Model
variable {B : Model X Ω Z W J} {P Q : Field X Ω Z} {u u' a a' m : ℝ} {j : ℕ}

variable {k : ℕ} {t : Fin k → ℝ}
lemma t_le (hs : ∑ i, t i^2 = 1) (i : Fin k) : t i ≤ 1 := by
  have h : t i^2 ≤ 1 := hs ▸ (single_le_sum (s := univ) (f := fun j => t j^2)
    (fun _ _ => sq_nonneg _) (mem_univ i))
  nlinarith

lemma scalar {H : Tests X} (E : Profile X) (s b u : ℝ)
    (hs : ∑ i, t i^2 = 1)
    (f : Fin k → X → ℝ) (hf : ∀ i x, |f i x| ≤ 1)
    (hh : ∀ g, (∀ x, |g x| ≤ 1) → H.ok g) :
    ∃ G : Cube k → X → ℝ, (∀ σ, H.ok (G σ)) ∧
      ∀ i, ∃ e, (E.test (u*(t i*s))).ok e ∧
        ∀ x, t i * f i x - liftCost * coeff G i x = b * t i * e x := by
  refine ⟨fun σ x => mix t (fun i => f i x) σ,
    fun σ => hh _ (fun x => mix_size hs (fun i => hf i x) σ),?_⟩
  intro i
  refine ⟨0,(E.test _).zero,fun x => ?_⟩
  rw [coeff,mix_coeff]
  simp

lemma lift_core (B : Model X Ω Z W J) {H : Profile X} {b s : ℝ} (hu : 0 < u)
    (full : B.U ≤ u → ∀ g, (∀ x, |g x| ≤ 1) → (H.test u).ok g)
    (step : 1 ≤ u → u < B.U → ∀ (k : ℕ) (t : Fin k → ℝ), (∀ i, 0 ≤ t i) →
      ∑ i, t i^2 = 1 → ∀ F : Fin k → Field X Ω Z,
        (∀ i, B.Good j (u*t i) (F i)) → (∀ i, u*t i < 1 → F i = 0) →
        ∃ L : Field X Ω Z →ₗ[ℝ] (X → ℝ), (∀ σ, (H.test u).ok (L (blend t F σ))) ∧
          ∀ i, ∃ e, ((B.raw B.K).test (u*t i*s)).ok e ∧
            ∀ x, B.read (F i) x - L (F i) x = b * e x) :
    Profile.Lift (B.raw j) H (B.raw B.K) liftCost b s u := by
  intro k t ht hs f hf
  have ut (i : Fin k) : u*t i ≤ u := mul_le_of_le_one_right hu.le (t_le hs i)
  by_cases h : B.U ≤ u
  · exact scalar _ _ _ _ hs f (fun i => ((B.raw j).test _).bound (hf i)) (full h)
  rcases lt_or_ge u 1 with hl|hl
  · refine ⟨0,fun _ => (H.test u).zero,fun i => ⟨0,((B.raw B.K).test _).zero,?_⟩⟩
    intro x
    rw [(B.raw j).off ((ut i).trans_lt hl) (hf i)]
    simp [coeff]
  choose F hg he hz using fun i => B.realize (mul_nonneg hu.le (ht i))
    ((ut i).trans_lt (lt_of_not_ge h)) (hf i)
  obtain ⟨L,hL,hR⟩ := step hl (lt_of_not_ge h) k t ht hs F hg hz
  refine ⟨fun σ => L (blend t F σ),hL,?_⟩
  intro i
  obtain ⟨e,he',h'⟩ := hR i
  rw [← mul_assoc]
  refine ⟨e,he',fun x => ?_⟩
  rw [he i,blend_coeff,← mul_sub,h']
  ring

def CanSmooth (B : Model X Ω Z W J) :=
  ∀ j < B.K, ∀ C : Finset X, (C.card : ℝ) ≤ B.U^2 → Nonempty (Smoothing B j C)

lemma first (ha : B.CanSmooth) (hj : j < B.K) (hu : 0 < u) :
    Profile.Lift (B.tower j) (twice (B.tower (j+1))) (B.tower B.K)
      liftCost (4*B.η) B.η⁻¹ u := by
  simp only [tower,min_eq_left hj.le,min_eq_left (show j+1 ≤ B.K from hj),min_self]
  refine B.lift_core hu ?_ ?_
  · intro h g hg
    simp only [twice,ite_eq_right (not_lt.mpr (B.up.trans h))]
    exact Or.inr ⟨by linarith [B.up],Or.inl ⟨by linarith,hg⟩⟩
  intro h h' k t ht hs F hf hz
  obtain ⟨C,hc,hl,hm⟩ := union_list hs hf hj
  obtain ⟨A⟩ := ha j hj C (hc.trans (by gcongr))
  refine ⟨B.reading.comp A.op,?_,fun i => residue A hj (mul_nonneg hu.le (ht i))
    (hz i) (hf i) (hl i)⟩
  intro σ
  simp only [twice,ite_eq_right (not_lt.mpr h),mul_comm u 2]
  exact advance A hj h hc (blend_meas hf σ) (blend_size hs hf σ) (blend_comp ht hs hf σ)
    (blend_lip ht hs hf σ (fun i => ((hf i).early hj).1)) (hm σ)

lemma last (B : Model X Ω Z W J) (hu : 0 < u) :
    Profile.Lift (B.tower B.K) (B.tower B.K) (B.tower B.K) liftCost 0 1 u := by
  simp only [tower,min_self]
  refine B.lift_core hu (fun h g hg => Or.inr ⟨B.up.trans h,Or.inl ⟨h,hg⟩⟩) ?_
  intro h _ k t ht hs F hf _
  refine ⟨B.reading,?_,fun i => ⟨0,((B.raw B.K).test _).zero,fun x => ?_⟩⟩
  · intro σ
    exact Or.inr ⟨h,Or.inr ⟨blend t F σ,⟨blend_meas hf σ,blend_size hs hf σ,blend_comp ht hs hf σ,
      fun hj => (lt_irrefl _ hj).elim,fun _ => blend_lip ht hs hf σ
        (fun i => by rw [zero_mul]; exact (hf i).late le_rfl)⟩,rfl⟩⟩
  change B.read (F i) x - B.read (F i) x = _
  simp

end Model

end SharpMetricCotype.Book
