import SharpMetricCotype.Price.Projection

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

lemma mean_act (h : Basic B R j u P) (x : X) (y : Ω) (t : I → ℝ) :
    (G.target R).mean t (G.act R P x y) =
      ∑ c ∈ C, G.weights.w x y c * R.mean (change G.hl G.ht (e (B.p c)) t) (P x y) := by
  let F (c : X) (z : I → (G.target R).Z) :=
    P x y (R.project (G.child c) ((G.target R).sample t z))
  change ((G.target R).avg I).av (fun z => ∑ c ∈ C, G.weights.w x y c * F c z) = _
  rw [Average.sum _ _ (fun c z => G.weights.w x y c * F c z)]
  apply sum_congr rfl
  intro c _
  rw [Average.mul]
  exact congrArg (G.weights.w x y c * ·) (Channel.selected G.ha G.hl G.ht
    (R:=R) (h.fiber x y) (h.bound x y) t (G.child c))

lemma good (hu : 1 ≤ u) (hc : (C.card:ℝ) ≤ u^2)
    (h : Basic B R j u P) (hl : Live B C P) :
    Good B e (G.target R) (j+1) u (G.act R P) := by
  refine ⟨G.basic R h hu,fun _ => ⟨⟨C,hc,G.live R hl⟩,?_⟩⟩
  intro x y t
  unfold localMean
  rw [G.mean_act R h,G.mean_act R h,← sum_sub_distrib]
  simp only [← mul_sub]
  refine G.weights.convex _ _ _ (fun c hc' hn => ?_)
    (mul_nonneg (zero_le_one.trans (B.mp _)) dist_nonneg)
  exact Noise.anchor (R:=R) G.ha G.hl G.ht (x:=e (B.p x)) (c:=e (B.p c))
    (G.weights.good _ _ _ hc' hn) G.smooth G.jump (h.fiber x y) (h.bound x y) t dist_nonneg
    (fun i => (Real.dist_eq _ _).symm.trans_le (dist_le_pi_dist _ _ i))

lemma error (hj : j < B.K) (h : Good B e R j u P) (hl : Live B C P) (x : X) (y : Ω) :
    |localMean B e R P x y - localMean B e (G.target R) (G.act R P) x y| ≤ B.η := by
  have he := B.ep
  by_cases hh : ∃ c ∈ C, B.on c x y
  · let a := e (B.p x)
    let d := localMean B e R P x y
    let v c := R.mean (change G.hl G.ht (e (B.p c)) a) (P x y)
    have ht : localMean B e (G.target R) (G.act R P) x y =
        ∑ c ∈ C, G.weights.w x y c * v c := G.mean_act R h.toBasic x y a
    rw [ht]
    change |d - _| ≤ _
    have hw : d = ∑ c ∈ C, G.weights.w x y c * d := by
      rw [← sum_mul,G.weights.full x y hh,one_mul]
    conv_lhs => arg 1; lhs; rw [hw]
    rw [← sum_sub_distrib]
    simp only [← mul_sub]
    apply G.weights.convex x y _ _ he.le
    intro c _ _
    rw [abs_sub_comm]
    refine ((h.early hj).2 x y _).trans (le_trans ?_ G.small)
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (B.mp j))
    have hpos := (Grids.geometry G.hl G.ht (P:=Grids.factor L*τ) rfl).1
    rw [dist_pi_le_iff (by rw [mul_assoc]; positivity : 0 ≤ 2*Grids.factor L*τ)]
    exact fun i => (Real.dist_eq _ _).trans_le (change_bound G.hl G.ht _ _ i)
  have hz : P x y = 0 := funext (hl _ _ hh)
  have hw : G.act R P x y = 0 := funext (G.live R hl _ _ hh)
  simp [localMean,Channel.mean,hz,hw,Average.const,he.le]

end Gate
end Projected

end SharpMetricCotype.Price
