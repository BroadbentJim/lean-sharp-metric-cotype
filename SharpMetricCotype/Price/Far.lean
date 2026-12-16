import SharpMetricCotype.Price.Signal

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Book Endpoint Lower MeasureTheory Noise Gaussian
open Endpoint.Square Book.Schedule
namespace Agenda
variable {n b K : ℕ} [NeZero (4*b)] (S : Agenda n b K)

open Projected

def witnessField (c : Position n b) (i : Idx n) : Field (Position n b) (Air n K) (Idx n → leaf.Z) :=
  fun x y z => S.signal 1 c x y * probe i (coord (code c) i) z

lemma test (c : Position n b) (i : Idx n) :
    Good S.model coord leaf 0 1 (S.witnessField c i) := by
  let a := coord (code c) i
  have hb (x y) : |S.signal 1 c x y| ≤ 1 := by
    rw [abs_of_nonneg (S.range _ _ _ _).1];exact (S.range _ _ _ _).2
  have hl (x y) : leaf.Lip 1 (S.witnessField c i x y) := by
    intro z w d hd h
    rw [witnessField,witnessField,← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb _ _)).trans (probe_lip i a z w d hd h)
  refine ⟨⟨fun x => ((S.measurable 1 c x).comp measurable_fst).mul
    ((probe_meas i a).comp measurable_snd),?_,?_,hl⟩,fun _ => ⟨⟨{c},by simp,?_⟩,?_⟩⟩
  · intro x y z
    rw [witnessField,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (probe_bound _ _ _)).trans (hb x y)
  · intro x v I
    obtain ⟨hi,he⟩ := S.witness c x v I
    refine ⟨_,hi,?_,fun y z => ?_⟩
    · simp only [Nat.cast_zero,zero_add,one_mul];exact he
    change |S.signal 1 c x (push x v I y) * probe i a z -
      S.signal 1 c (next x v) y * probe i a z| ≤ _
    rw [← sub_mul,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (probe_bound _ _ _)
  · intro x y hn z
    have hh : S.signal 1 c x y = 0 := by
      refine le_antisymm (le_of_not_gt fun hp => ?_) (S.range _ _ _ _).1
      exact hn ⟨c,mem_singleton_self _,Gaussian.support S.p _ _ hp⟩
    simp [witnessField,hh]
  intro x y t
  let w := coord (code x)
  refine (Channel.couple (R:=leaf) (x:=t) (y:=w)
    ((probe_meas i a).const_mul (S.signal 1 c x y))
    (hl x y) zero_le_one (dist_nonneg (x:=t) (y:=w)) ?_).trans ?_
  · intro k
    rw [abs_sub_comm,← Real.dist_eq]
    exact dist_le_pi_dist _ _ k
  rw [one_mul,one_mul]
  exact le_mul_of_one_le_left dist_nonneg (S.mp _)

lemma far_one (c x : Position n b) (i : Idx n)
    (h : coord (code c) i - coord (code x) i = 1) :
    ∃ f, ((raw S.model coord leaf 0).test 1).ok f ∧ 1/4 ≤ f c - f x := by
  let a := coord (code c) i
  let g := probe i a
  let P := S.witnessField c i
  refine ⟨_,Or.inr ⟨le_rfl,Or.inr ⟨P,S.test c i,rfl⟩⟩,?_⟩
  have he (z) : out S.model coord leaf P z = S.avg.av (fun y =>
      S.signal 1 c z y * leaf.mean (coord (code z)) g) := by
    change S.avg.av (fun y => (leaf.avg _).av (fun w => S.signal 1 c z y *
      g (leaf.sample (coord (code z)) w))) = _
    simp only [Average.mul,Channel.mean]
  rw [he,he]
  simp only [S.self,one_mul,S.avg.const]
  have hc : 1/4 ≤ leaf.mean (coord (code c)) g := by
    unfold g a
    rw [probe_mean]
    simpa using clip_signal
  have hn : S.avg.av (fun y => S.signal 1 c x y * leaf.mean (coord (code x)) g) ≤ 0 := by
    rw [S.avg.eq ((Ranks.bounded _ (S.measurable 1 c x) (a:=1) (fun y => by
      rw [abs_of_nonneg (S.range _ _ _ _).1];exact (S.range _ _ _ _).2)).mul_const _)]
    exact integral_nonpos fun y => mul_nonpos_of_nonneg_of_nonpos (S.range _ _ _ _).1
      (probe_neg i a _ h)
  linarith only [hc,hn]

theorem far [NeZero b] (c : Position n b) (j : Fin n) :
    ∃ f, ((raw S.model coord leaf 0).test 1).ok f ∧ 1/4 ≤ f c - f (c+axis (4*b) j) := by
  obtain ⟨i,hi⟩ := Two.far_walk c j
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hi with h|h
  · obtain ⟨f,hf,he⟩ := S.far_one (c+axis (4*b) j) c i h
    exact ⟨-f,((raw S.model coord leaf 0).test 1).neg hf,by simp only [Pi.neg_apply];linarith only [he]⟩
  exact S.far_one c _ i (by rw [← neg_sub]; exact neg_eq_iff_eq_neg.mpr h)
end Agenda

end SharpMetricCotype.Price
