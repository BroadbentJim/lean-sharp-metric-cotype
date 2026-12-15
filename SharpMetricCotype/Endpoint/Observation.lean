import SharpMetricCotype.Endpoint.Euclid

/-! Scalar readings on a lattice, with an independent finite observation. -/
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

open Lower
variable {S Ω Z : Type} [Fintype Ω]

structure Observation (S Ω : Type) [Fintype Ω] where
  root : S → Ω → ℝ
  pos : ∀ x w, 0 ≤ root x w
  unit : ∀ x, ∑ w, root x w ^ 2 = 1

namespace Observation
variable (B : Observation S Ω)

lemma one (x : S) : size (B.root x) = 1 := by simp [size,B.unit]

def read (p : S → Z) (F : Ω → Z → ℝ) (x : S) := ∑ w, B.root x w * F w (p x)

structure Envelope (a : Ω → ℝ) : Prop where
  nn : ∀ w, 0 ≤ a w
  small : ∑ w, a w ^ 2 ≤ 1

lemma overlap {a : Ω → ℝ} (ha : Envelope a) (x : S) :
    ∑ w, B.root x w * a w ≤ 1 := by
  refine (schwarz _ _).trans ?_
  rw [one,one_mul]
  exact size_le zero_le_one (by simpa using ha.small)

structure Reading (d : Z → Z → ℝ) (M : ℝ) (a : Ω → ℝ) (F : Ω → Z → ℝ) : Prop where
  env : Envelope a
  small : ∀ w z, |F w z| ≤ a w
  lip : ∀ w y z, |F w y - F w z| ≤ M * a w * d y z

def tests (p : S → Z) (d : Z → Z → ℝ) (M : ℝ) : Tests S where
  ok f := ∃ a F, Reading d M a F ∧ f = B.read p F
  zero := by
    refine ⟨0,0,⟨⟨fun _ => le_rfl,by simp⟩,by simp,by simp⟩,?_⟩
    ext; simp [read]
  neg := by
    rintro f ⟨a,F,h,rfl⟩
    refine ⟨a,-F,⟨h.env,by simpa using h.small,?_⟩,?_⟩
    · intro w y z
      simp only [Pi.neg_apply, neg_sub_neg,abs_sub_comm (F w z)]
      exact h.lip w y z
    ext; simp [read,mul_neg]
  bound := by
    rintro f ⟨a,F,h,rfl⟩ x
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (B.overlap h.env x))
    apply sum_le_sum
    intro w _
    rw [abs_mul,abs_of_nonneg (B.pos x w)]
    exact mul_le_mul_of_nonneg_left (h.small _ _) (B.pos x w)

lemma short {p : S → Z} {d : Z → Z → ℝ} {M : ℝ} (hM : 0 ≤ M)
    {f : S → ℝ} (hf : (B.tests p d M).ok f) (x y : S) (hd : 0 ≤ d (p x) (p y)) :
    f x - f y ≤ size (B.root x - B.root y) + M * d (p x) (p y) := by
  obtain ⟨a,F,h,rfl⟩ := hf
  have h₁ : size (fun w => F w (p x)) ≤ 1 := by
    apply size_le zero_le_one
    rw [one_pow]
    refine le_trans (sum_le_sum ?_) h.env.small
    intro w _
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h.small w (p x)) 2
  have h₂ := (schwarz (B.root x - B.root y) (fun w => F w (p x))).trans
    (mul_le_of_le_one_right (size_nn _) h₁)
  have h₃ := mul_le_of_le_one_right (mul_nonneg hM hd) (B.overlap h.env y)
  refine le_trans ?_ (add_le_add h₂ h₃)
  simp only [read, ← sum_sub_distrib, Pi.sub_apply, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  have g := mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (h.lip w (p x) (p y))) (B.pos y w)
  linarith

lemma long_reading {p : S → Z} {d : Z → Z → ℝ} {M : ℝ} (x y : S)
    (g : Z → ℝ) (hg : ∀ z, |g z| ≤ 1) (hl : ∀ y z, |g y - g z| ≤ M * d y z)
    (hx : g (p x) = 1) (hy : g (p y) ≤ 0) :
    ∃ f, (B.tests p d M).ok f ∧ 1 ≤ f x - f y := by
  let F := fun w z => B.root x w * g z
  refine ⟨B.read p F,⟨B.root x,F,⟨⟨B.pos x,(B.unit x).le⟩,?_,?_⟩,rfl⟩,?_⟩
  · intro w z
    unfold F
    rw [abs_mul,abs_of_nonneg (B.pos _ _)]
    exact mul_le_of_le_one_right (B.pos x w) (hg z)
  · intro w u v
    simp only [F,← mul_sub, abs_mul,abs_of_nonneg (B.pos x w)]
    exact (mul_le_mul_of_nonneg_left (hl u v) (B.pos x w)).trans_eq (by ring)
  have he : B.read p F x = 1 := by simp only [read,F,hx,mul_one,← sq,B.unit]
  rw [he]
  rw [le_sub_iff_add_le,add_le_iff_nonpos_right]
  exact (sum_nonpos fun w _ =>
    mul_nonpos_of_nonneg_of_nonpos (B.pos y w)
      (mul_nonpos_of_nonneg_of_nonpos (B.pos x w) hy))

end Observation

end SharpMetricCotype.Endpoint
