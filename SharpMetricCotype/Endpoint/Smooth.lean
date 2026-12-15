import SharpMetricCotype.Endpoint.Product

/-! The selector and smoothing operators are chosen before any signs.
Their deterministic error bounds suffice for every tuple length. -/
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

open Lower Observation
variable {S Ω Z : Type} [Fintype Ω]
variable {d : Z → Z → ℝ} {M L η : ℝ} {p : S → Z} {B : Observation S Ω}

structure Smoothing (B : Observation S Ω) (p : S → Z) (d : Z → Z → ℝ)
    (M L η : ℝ) (a : Ω → ℝ) where
  op : Ω → (Z → ℝ) →ₗ[ℝ] (Z → ℝ)
  err : S → Ω → ℝ
  nn : ∀ x w, 0 ≤ err x w
  avg : ∀ x, ∑ w, B.root x w * err x w * a w ≤ 6*η
  small : ∀ w (g : Z → ℝ) (c : ℝ), (∀ z, |g z| ≤ c) → ∀ z, |op w g z| ≤ c
  lip : ∀ w (g : Z → ℝ) (c : ℝ), (∀ z, |g z| ≤ c) →
    ∀ y z, |op w g y - op w g z| ≤ L * c * d y z
  approx : ∀ w (g : Z → ℝ) (c : ℝ), (∀ z, |g z| ≤ c) →
    (∀ y z, |g y - g z| ≤ M * c * d y z) →
    ∀ x, |g (p x) - op w g (p x)| ≤ err x w * c

variable {k : ℕ} {t : Fin k → ℝ} {a : Fin k → Ω → ℝ} {F : Fin k → Ω → Z → ℝ}
    (R : Smoothing B p d M L η (pooled t a))

def Smoothing.output (F : Fin k → Ω → Z → ℝ) (σ : Cube k) (w : Ω) :=
  R.op w (prodLift t a F σ w)

lemma Smoothing.singleton (hF : ∀ i, Reading d M (a i) (F i)) (i : Fin k) (w : Ω) (z : Z) :
    liftCost * (𝔼 σ, sign (σ i) * R.output F σ w z) = t i * R.op w (F i w) z := by
  have h : liftCost • (fun y => 𝔼 σ, sign (σ i) * prodLift t a F σ w y) =
      t i • F i w :=
    funext fun y => prodLift_recover t (fun j => (hF j).small) i w y
  have e := congrArg (R.op w) h
  rw [map_smul,map_smul] at e
  unfold Smoothing.output
  rw [commute_coeff (R.op w) (fun σ => prodLift t a F σ w)]
  exact congrFun e z

lemma Smoothing.error (hF : ∀ i, Reading d M (a i) (F i)) (x : S) :
    ∑ i, (t i * B.read p (F i) x -
      liftCost * coeff (fun σ => B.read p (R.output F σ)) i x)^2 ≤ (6*η)^2 := by
  let E (w : Ω) (i : Fin k) :=
    B.root x w * t i * (F i w (p x) - R.op w (F i w) (p x))
  have he (i : Fin k) :
      t i * B.read p (F i) x -
      liftCost * coeff (fun σ => B.read p (R.output F σ)) i x = ∑ w, E w i := by
    simp only [Observation.read,coeff,mul_sum,expect_sum_comm, ← sum_sub_distrib]
    apply sum_congr rfl
    intro w _
    rw [show (𝔼 σ, sign (σ i) * (B.root x w * R.output F σ w (p x))) =
        B.root x w * (𝔼 σ, sign (σ i) * R.output F σ w (p x)) by
          simp only [mul_expect,mul_left_comm (sign _) (B.root x w)],
        mul_left_comm liftCost, R.singleton hF]
    unfold E; ring
  simp_rw [he]
  rw [← size_sq (fun i => ∑ w, E w i)]
  apply pow_le_pow_left₀ (size_nn _)
  refine (size_sum E).trans (le_trans (sum_le_sum ?_) (R.avg x))
  intro w _
  apply size_scale_bound _ (fun i => t i * a i w) (mul_nonneg (B.pos x w) (R.nn x w))
  intro i
  have he' := R.approx w _ _ ((hF i).small w) ((hF i).lip w) x
  have hh := mul_le_mul_of_nonneg_left he' (mul_nonneg (B.pos x w) (abs_nonneg (t i)))
  simp only [E,abs_mul,abs_of_nonneg (B.pos x w),abs_of_nonneg ((hF i).env.nn w)]
  exact hh.trans_eq (by ring)

theorem smooth_lift
    (hs : ∀ a, Envelope a → Nonempty (Smoothing B p d M L η a)) :
    TwoLift (B.tests p d M) (B.tests p d L) η := by
  intro k t ht hts f hf
  change ∀ i, ∃ a F, Reading d M a F ∧ f i = B.read p F at hf
  choose a F hF he using hf
  have ha := pooled_env hts (fun i => (hF i).env)
  obtain ⟨R⟩ := hs _ ha
  refine ⟨fun σ => B.read p (R.output F σ),?_,?_⟩
  · intro σ
    refine ⟨_,R.output F σ,⟨ha,?_,?_⟩,rfl⟩
    · exact fun w => R.small w _ _ (prodLift_bound t (fun i => (hF i).small) σ w)
    · exact fun w => R.lip w _ _ (prodLift_bound t (fun i => (hF i).small) σ w)
  intro x
  simp_rw [he]
  exact R.error hF x

end SharpMetricCotype.Endpoint
