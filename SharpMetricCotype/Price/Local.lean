import SharpMetricCotype.Price.Advance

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

def Steps (B : Model X Ω Z W J) (e : Z → I → ℝ) :=
  ∀ x v i, |e (B.p (B.next x v)) i - e (B.p x) i| ≤ B.Δ

lemma Basic.compare (h : Basic B R j u P) (e : Z → I → ℝ) (x : X) (v : W)
    (S : Finset J) :
    ∃ g : Ω → ℝ, Integrable g B.law.μ ∧ B.law.av g ≤ ((j+1:ℝ)*u)*B.toll B.η S ∧
      ∀ y, |R.mean (e (B.p (B.next x v))) (P x (B.move x v S y)) -
        localMean B e R P (B.next x v) y| ≤ g y := by
  obtain ⟨g,hi,hg,hd⟩ := h.close x v S
  refine ⟨g,hi,hg,fun y => ?_⟩
  let a := e (B.p (B.next x v))
  unfold localMean Channel.mean
  rw [← Average.sub]
  exact (R.avg I).bound (((h.fiber x _).comp (R.meas_sample a)).sub
    ((h.fiber (B.next x v) y).comp (R.meas_sample a))) (fun z => hd y _)

lemma Basic.local_change (h : Basic B R j u P) (ha : 0 ≤ A) (he : Steps B e) (hu : 0 ≤ u)
    (x : X) (v : W) (S : Finset J) :
    ∃ g : Ω → ℝ, Integrable g B.law.μ ∧ B.law.av g ≤ (j+1+A)*u*B.toll 1 S ∧
      ∀ y, |localMean B e R P x (B.move x v S y) - localMean B e R P (B.next x v) y| ≤ g y := by
  obtain ⟨g,hi,hg,hd⟩ := h.compare e x v S
  refine ⟨fun y => u*(A*B.Δ)+g y,(integrable_const _).add hi,?_,?_⟩
  · rw [Average.add,Average.const]
    have h1 : B.Δ ≤ B.toll 1 S := by
      unfold Model.toll
      have hs : 0 ≤ ∑ i ∈ Sᶜ, B.D i := sum_nonneg fun _ _ => (B.Dp _).le
      nlinarith [B.dp]
    have h2 : B.toll B.η S ≤ B.toll 1 S :=
      mul_le_mul_of_nonneg_left (add_le_add_left B.es _) B.dp.le
    linarith only [hg,mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ u*A),
      mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (j+1:ℝ)*u)]
  intro y
  exact (abs_sub_le _ _ _).trans (add_le_add (Channel.couple (h.fiber x _)
    (h.lip x _) ha B.dp.le (he x v)) (hd y))

end Projected

end SharpMetricCotype.Price
