import SharpMetricCotype.Price.Local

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

namespace Gate
variable {C : Finset X} (G : Gate B e j C A L τ) (R : Channel A) {P : Field X Ω (I → R.Z)}

lemma residual {D : ℝ} (hD : 2*j+3+A+A*L ≤ D) (hj : j < B.K)
    (he : Steps B e) (hz : u < 1 → P = 0)
    (h : Good B e R j u P) (hl : Live B C P) :
    ∃ err, ((B.raw B.K).test (u*(D/B.η))).ok err ∧
      ∀ x, out B e R P x - out B e (G.target R) (G.act R P) x = B.η * err x := by
  rcases lt_or_ge u 1 with hu|hu
  · exact ⟨0,((B.raw B.K).test _).zero,fun x => by simp [hz hu]⟩
  have hp := B.ep
  have ha := G.ha
  have hL := G.hl
  have hg := G.basic R h.toBasic hu
  let a := localMean B e R P
  let b := localMean B e (G.target R) (G.act R P)
  let F : Field X Ω Z := fun x y _ => B.η⁻¹ * (a x y - b x y)
  refine ⟨B.read F,Or.inr ⟨?_,Or.inr ⟨F,?_,rfl⟩⟩,?_⟩
  · have ht : 1 ≤ D/B.η := (one_le_div hp).mpr
      (by nlinarith [B.es, Nat.cast_nonneg (α:=ℝ) j])
    exact one_le_mul_of_one_le_of_one_le hu ht
  · refine ⟨fun x _ => ((h.meas_mean e x).sub (hg.meas_mean e x)).const_mul _,?_,?_,
        fun hx => (lt_irrefl _ hx).elim,by simp [Model.Lip,F]⟩
    · intro x y z
      unfold F
      rw [abs_mul,abs_of_pos (inv_pos.mpr hp),← div_eq_inv_mul,div_le_one hp]
      exact G.error R hj h hl x y
    intro x v S
    obtain ⟨g,hi,hg',hd⟩ := h.local_change ha he (by positivity) x v S
    obtain ⟨f,hi',hf',hd'⟩ := hg.local_change (by positivity) he (by positivity) x v S
    refine ⟨fun y => B.η⁻¹*(g y + f y),(hi.add hi').const_mul _,?_,?_⟩
    · rw [Average.mul,Average.add]
      have ht : B.toll 1 S ≤ B.toll (B.tag B.K) S := by
        simp only [Model.tag,lt_self_iff_false,ite_false,Model.toll]
        exact mul_le_mul_of_nonneg_left (by linarith) B.dp.le
      have h0 : 0 ≤ D := by nlinarith [Nat.cast_nonneg (α:=ℝ) j]
      rw [← div_eq_inv_mul,← mul_div_assoc,div_mul_eq_mul_div,
        div_le_div_iff_of_pos_right hp]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ u*D))
      push_cast at hf'
      linarith only [hg',hf',mul_le_mul_of_nonneg_right hD
        (mul_nonneg (by positivity : 0 ≤ u) (B.toll_nn zero_le_one S))]
    intro y z
    unfold F
    rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hp),sub_sub_sub_comm]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hd y) (hd' y))) (by positivity)
  intro x
  change B.law.av (a x) - B.law.av (b x) = B.η * B.law.av (fun y => B.η⁻¹ * (a x y - b x y))
  rw [Average.mul,Average.sub,mul_inv_cancel_left₀ hp.ne']

end Gate

theorem lift {D : ℝ} (ha : 0 ≤ A) (hl : 2 < L) (ht : 0 < τ)
    (hD : 2*j+3+A+A*L ≤ D) (hj : j < B.K) (he : Steps B e)
    (gates : ∀ C : Finset X, (C.card:ℝ) ≤ B.U^2 → Nonempty (Gate B e j C A L τ))
    (hu : 0 < u) :
    Profile.Lift (raw B e R j) (raw B e (double R ha hl ht) (j+1)) (B.raw B.K)
      liftCost B.η (D/B.η) u := by
  refine lift_core B e R hu (fun h g hg => Or.inr ⟨B.up.trans h,Or.inl ⟨h,hg⟩⟩) ?_
  intro h h' k t ht' hs F hf hz
  obtain ⟨C,hc,hf',hm⟩ := unionLive hs hf hj
  obtain ⟨G⟩ := gates C (hc.trans (by gcongr))
  refine ⟨(out B e (G.target R)).comp (G.act R),?_,fun i =>
    G.residual R hD hj he (hz i) (hf i) (hf' i)⟩
  exact fun σ => Or.inr ⟨h,Or.inr ⟨_,G.good R h hc (combine ht' hs hf σ) (hm σ),rfl⟩⟩
end Projected

end SharpMetricCotype.Price
