import SharpMetricCotype.Price.Anchor
import SharpMetricCotype.Book.Averaging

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

def Close (B : Model X Ω Z W J) (a : ℝ) {D : Type} (P : Field X Ω D) :=
  ∀ x v S, ∃ g : Ω → ℝ, Integrable g B.law.μ ∧ B.law.av g ≤ a * B.toll B.η S ∧
    ∀ y z, |P x (B.move x v S y) z - P (B.next x v) y z| ≤ g y

def Live (B : Model X Ω Z W J) (C : Finset X) {D : Type} (P : Field X Ω D) :=
  ∀ x y, (¬∃ c ∈ C, B.on c x y) → ∀ z, P x y z = 0

def localMean (B : Model X Ω Z W J) (e : Z → I → ℝ) (R : Channel A)
    (P : Field X Ω (I → R.Z)) (x : X) (y : Ω) := R.mean (e (B.p x)) (P x y)

def out (B : Model X Ω Z W J) (e : Z → I → ℝ) (R : Channel A) :
    Field X Ω (I → R.Z) →ₗ[ℝ] X → ℝ where
  toFun P x := B.law.av (fun y => localMean B e R P x y)
  map_add' P Q := by
    ext x
    simp only [localMean,Channel.mean,Pi.add_apply,Average.add]
  map_smul' a P := by
    ext x
    simp only [localMean,Channel.mean,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Average.mul]

structure Basic (B : Model X Ω Z W J) (R : Channel A) (j : ℕ) (u : ℝ)
    (P : Field X Ω (I → R.Z)) : Prop where
  meas : ∀ x, Measurable (Function.uncurry (P x))
  bound : ∀ x y z, |P x y z| ≤ 1
  close : Close B ((j+1:ℝ)*u) P
  lip : ∀ x y, R.Lip u (P x y)

structure Good (B : Model X Ω Z W J) (e : Z → I → ℝ) (R : Channel A) (j : ℕ)
    (u : ℝ) (P : Field X Ω (I → R.Z)) : Prop extends Basic B R j u P where
  early : j < B.K →
    (∃ C : Finset X, (C.card : ℝ) ≤ u^2 ∧ Live B C P) ∧
    ∀ x y t, |R.mean t (P x y) - localMean B e R P x y| ≤ B.M j * dist t (e (B.p x))

omit [Fintype I] in
lemma Basic.fiber (h : Basic B R j u P) (x : X) (y : Ω) : Measurable (P x y) :=
  (h.meas x).comp (measurable_const.prodMk measurable_id)

lemma Basic.meas_mean (h : Basic B R j u P) (e : Z → I → ℝ) (x : X) :
    Measurable (localMean B e R P x) :=
  Channel.mean_meas (R:=R) (h.meas x) (h.bound x) _

lemma Basic.value (h : Basic B R j u P) (e : Z → I → ℝ) (x : X) (y : Ω) :
    |localMean B e R P x y| ≤ 1 := Channel.mean_bound (R:=R) (h.fiber x y) (h.bound x y) _

lemma Basic.output (h : Basic B R j u P) (e : Z → I → ℝ) (x : X) :
    |out B e R P x| ≤ 1 := B.law.bound (h.meas_mean e x) (h.value e x)

lemma Good.mono (h : Good B e R j u P) (hu : 0 ≤ u) {v : ℝ} (hv : u ≤ v) :
    Good B e R j v P := by
  refine ⟨⟨h.meas,h.bound,?_,?_⟩,?_⟩
  · intro x w S
    obtain ⟨g,hi,hg,hd⟩ := h.close x w S
    exact ⟨g,hi,hg.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv
      (by positivity)) (B.toll_nn B.ep.le S)),hd⟩
  · exact fun x y z w d hd hzw => (h.lip x y z w d hd hzw).trans (mul_le_mul_of_nonneg_right hv hd)
  intro hj
  obtain ⟨⟨C,hc,hl⟩,ha⟩ := h.early hj
  exact ⟨⟨C,hc.trans (pow_le_pow_left₀ hu hv 2),hl⟩,ha⟩

lemma Good.neg (h : Good B e R j u P) : Good B e R j u (-P) := by
  refine ⟨⟨fun x => (h.meas x).neg,by simpa using h.bound,?_,?_⟩,?_⟩
  · intro x w S
    obtain ⟨g,hi,hg,hd⟩ := h.close x w S
    refine ⟨g,hi,hg,fun y z => ?_⟩
    simpa only [Pi.neg_apply,neg_sub_neg,abs_sub_comm] using hd y z
  · intro x y z w d hd hz
    simpa only [Pi.neg_apply,neg_sub_neg,abs_sub_comm] using h.lip x y z w d hd hz
  intro hj
  obtain ⟨⟨C,hc,hl⟩,ha⟩ := h.early hj
  refine ⟨⟨C,hc,fun x y ht z => by simp [hl x y ht z]⟩,fun x y t => ?_⟩
  have he (t) : R.mean t ((-P) x y) = -R.mean t (P x y) := map_neg (R.avg I).av _
  unfold localMean
  rw [he,he,neg_sub_neg,abs_sub_comm]
  exact ha x y t

lemma zero (B : Model X Ω Z W J) (e : Z → I → ℝ) (R : Channel A) (j : ℕ)
    (hu : 0 ≤ u) : Good B e R j u 0 := by
  refine ⟨⟨fun _ => measurable_const,by simp,?_,?_⟩,?_⟩
  · intro x v S
    exact ⟨0,integrable_zero _ _ _,by rw [map_zero]; exact mul_nonneg (by positivity) (B.toll_nn B.ep.le S),by simp⟩
  · intro x y z w d hd _
    simpa using mul_nonneg hu hd
  intro _
  refine ⟨⟨∅,by simp [sq_nonneg],by simp [Live]⟩,?_⟩
  intro x y t
  have hm : 0 ≤ B.M j := zero_le_one.trans (B.mp j)
  simpa [localMean,Channel.mean] using mul_nonneg hm (dist_nonneg (x:=t) (y:=e (B.p x)))
end Projected

end SharpMetricCotype.Price
