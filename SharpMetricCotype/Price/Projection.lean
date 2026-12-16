import SharpMetricCotype.Price.Mix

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

def valid (B : Model X Ω Z W J) (e : Z → I → ℝ) (τ : ℝ) (s : ℕ) (c : X) (x : Z) :=
  (univ.filter (fun i => τ < |e x i-e (B.p c) i|)).card ≤ s

structure Gate (B : Model X Ω Z W J) (e : Z → I → ℝ) (j : ℕ) (C : Finset X) (A L τ : ℝ) where
  ha : 0 ≤ A
  hl : 2 < L
  ht : 0 < τ
  s : ℕ
  smooth : A*L*Real.sqrt s ≤ B.M (j+1)
  jump : 2/τ ≤ B.M (j+1)
  small : B.M j*(2*Grids.factor L*τ) ≤ B.η
  weights : Model.Weights B C (valid B e τ s)

namespace Gate
variable {C : Finset X} (G : Gate B e j C A L τ) (R : Channel A) {P : Field X Ω (I → R.Z)}

abbrev target := double R G.ha G.hl G.ht
def child (c : X) := pick G.hl G.ht (e (B.p c))

def act : Field X Ω (I → R.Z) →ₗ[ℝ] Field X Ω (I → (G.target R).Z) where
  toFun P x y z := ∑ c ∈ C, G.weights.w x y c * P x y (R.project (G.child c) z)
  map_add' P Q := by ext; simp [mul_add,sum_add_distrib]
  map_smul' a P := by
    ext
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

lemma live (h : Live B C P) : Live B C (G.act R P) := by
  intro x y hx z
  simp [act,h x y hx]

lemma close (h : Basic B R j u P) (hu : 1 ≤ u) :
    Close B (((↑(j+1:ℕ):ℝ)+1)*u) (G.act R P) := by
  intro x v T
  let p := G.weights
  obtain ⟨g,hi,hg,h'⟩ := h.close x v T
  refine ⟨fun y => g y + ∑ c ∈ C, |p.w x (B.move x v T y) c - p.w (B.next x v) y c|,
    hi.add (p.weight_int x v T),?_,?_⟩
  · rw [B.law.add,Nat.cast_add,Nat.cast_one]
    refine (add_le_add hg (p.osc x v T)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hu (B.toll_nn B.ep.le T)]
  intro y z
  let y' := B.move x v T y
  let x' := B.next x v
  let a (c : X) := R.project (G.child c) z
  refine (abs_sub_le _ (∑ c ∈ C, p.w x y' c * P x' y (a c)) _).trans (add_le_add ?_ ?_)
  · change |(∑ c ∈ C, p.w x y' c * P x y' (a c)) - _| ≤ _
    rw [← sum_sub_distrib]
    simp only [← mul_sub]
    exact p.convex _ _ _ (fun c _ _ => h' y (a c))
      ((abs_nonneg _).trans (h' y (R.sample (e (B.p x)) (fun i => z i false))))
  change |_ - (∑ c ∈ C, p.w x' y c * P x' y (a c))| ≤ _
  simp only [← sum_sub_distrib,← sub_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (h.bound _ _ _)

lemma basic (h : Basic B R j u P) (hu : 1 ≤ u) :
    Basic B (G.target R) (j+1) u (G.act R P) := by
  refine ⟨?_,?_,G.close R h hu,?_⟩
  · intro x
    change Measurable (fun w : Ω × (I → Bool → R.Z) =>
      ∑ c ∈ C, G.weights.w x w.1 c * P x w.1 (R.project (G.child c) w.2))
    refine Finset.measurable_sum _ fun c _ => ((G.weights.measurable x c).comp measurable_fst).mul ?_
    exact (h.meas x).comp (measurable_fst.prodMk ((R.meas_project _).comp measurable_snd))
  · intro x y z
    exact G.weights.convex x y (fun c => P x y (R.project (G.child c) z))
      (fun _ _ _ => h.bound x y _) zero_le_one
  intro x y z w d hd hzw
  simp only [act,LinearMap.coe_mk,AddHom.coe_mk,← sum_sub_distrib,← mul_sub]
  exact G.weights.convex x y _ (fun c _ _ =>
    Channel.lip_project G.ha G.hl G.ht (h.lip x y) (G.child c) z w d hd hzw)
      (mul_nonneg (zero_le_one.trans hu) hd)

end Gate
end Projected

end SharpMetricCotype.Price
