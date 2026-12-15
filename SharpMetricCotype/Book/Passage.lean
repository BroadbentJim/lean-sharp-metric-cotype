import SharpMetricCotype.Book.Blend
noncomputable section
open Finset Enflo Real
open scoped BigOperators
namespace SharpMetricCotype.Book
open Endpoint Lower Transport MeasureTheory

variable {X Ω Z W J : Type} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
namespace Model
variable {B : Model X Ω Z W J} {P Q : Field X Ω Z} {u u' a a' m : ℝ} {j : ℕ}


def freeze (B : Model X Ω Z W J) (P : Field X Ω Z) : Field X Ω Z :=
  fun x y _ => P x y (B.p x)

lemma freeze_comp (h : B.Comp B.η u P) (hl : B.Lip m P)
    (hm : 0 ≤ m) (h1 : u ≤ u') (h2 : u*B.η + m ≤ u'*2) : B.Comp 2 u' (B.freeze P) := by
  intro x v I
  obtain ⟨g,gi,hg,hx⟩ := h x v I
  refine ⟨fun y => g y + m*B.Δ,gi.add (integrable_const _),?_,?_⟩
  · rw [B.law.add g (fun _ => m*B.Δ), show B.law.av (fun _ => m*B.Δ) = _ from B.law.const _]
    refine (add_le_add hg le_rfl).trans ?_
    have hp := B.dp
    have hc : 0 ≤ ∑ i ∈ Iᶜ, B.D i := sum_nonneg fun i _ => (B.Dp i).le
    unfold toll
    linarith only [mul_le_mul_of_nonneg_right h2 hp.le,
      mul_le_mul_of_nonneg_right h1 (mul_nonneg hp.le hc)]
  intro y z
  exact (abs_sub_le _ (P (B.next x v) y (B.p x)) _).trans (add_le_add (hx y _)
    ((hl _ _ _ _).trans (mul_le_mul_of_nonneg_left (B.short x v) hm)))

structure Smoothing (B : Model X Ω Z W J) (j : ℕ) (C : Finset X) where
  op : Field X Ω Z →ₗ[ℝ] Field X Ω Z
  meas : ∀ {P}, Borel P → Borel (op P)
  bound : ∀ {P}, (∀ x y z, |P x y z| ≤ 1) → ∀ x y z, |op P x y z| ≤ 1
  live : ∀ {P}, B.Live C P → B.Live C (op P)
  price : ∀ {P}, (∀ x y z, |P x y z| ≤ 1) → B.Lip (B.M (j+1)) (op P)
  couple : ∀ {P u}, 0 ≤ u → B.Lip u P → B.Lip (2*u) (op P)
  comparison : ∀ {P u}, (∀ x y z, |P x y z| ≤ 1) → B.Comp B.η u P →
    B.Comp B.η (u+1) (op P)
  near : ∀ {P}, B.Live C P → B.Lip (B.M j) P → ∀ x y,
    |P x y (B.p x) - op P x y (B.p x)| ≤ 2*B.η

variable {C : Finset X} (A : Smoothing B j C)
include A
lemma advance (hj : j < B.K) (hu : 1 ≤ u) (hc : (C.card : ℝ) ≤ u^2)
    (hb : Borel P) (hs : ∀ x y z, |P x y z| ≤ 1) (hp : B.Comp (B.tag j) u P)
    (hl : B.Lip u P) (h : B.Live C P) :
    ((B.raw (j+1)).test (2*u)).ok (B.read (A.op P)) := by
  rw [tag,ite_eq_left hj] at hp
  have hu' : 0 ≤ u := by linarith
  have hm := A.couple hu' hl
  have ht := (A.comparison hs hp).mono B.ep.le (by linarith : u+1 ≤ 2*u)
  refine Or.inr ⟨by linarith,Or.inr ?_⟩
  by_cases h' : j+1 < B.K
  · exact ⟨A.op P,⟨A.meas hb,A.bound hs,by rwa [tag,ite_eq_left h'],fun _ =>
      ⟨hm,A.price hs,C,hc.trans (by nlinarith),A.live h⟩,fun h => (h.not_gt h').elim⟩,rfl⟩
  refine ⟨B.freeze (A.op P),⟨fun x _ => A.meas hb x _,fun x y _ => A.bound hs x y _,?_,fun h => (h' h).elim,?_⟩,rfl⟩
  · rw [tag,ite_eq_right h']
    exact freeze_comp ht hm (by positivity) le_rfl (by nlinarith [B.es])
  simp [Lip,freeze]

lemma residue (hj : j < B.K) (hu : 0 ≤ u) (hs : u < 1 → P = 0)
    (hp : B.Good j u P) (h : B.Live C P) :
    ∃ e, ((B.raw B.K).test (u*B.η⁻¹)).ok e ∧ ∀ x,
      B.read P x - B.read (A.op P) x = 4*B.η * e x := by
  rcases lt_or_ge u 1 with hu1|hu1
  · rw [hs hu1,map_zero]
    exact ⟨0,(B.tests _ _).zero,by simp⟩
  have hη := B.ep
  have hc := hp.comp
  rw [tag,ite_eq_left hj] at hc
  have h1 := A.comparison hp.size hc
  let R := P - A.op P
  have h2 : B.Comp B.η (2*u+1) R := by
    intro x v I
    obtain ⟨f,fi,hf,hf'⟩ := hc x v I
    obtain ⟨g,gi,hg,hg'⟩ := h1 x v I
    refine ⟨fun y => f y+g y,fi.add gi,by rw [B.law.add];linarith,?_⟩
    intro y z
    dsimp only [R,Pi.sub_apply]
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add (hf' y z) (hg' y z))
  have h3 : B.Lip (3*u) R := by
    intro x y z w
    dsimp only [R,Pi.sub_apply]
    rw [sub_sub_sub_comm]
    have hh := (hp.early hj).1
    exact (abs_sub _ _).trans ((add_le_add (hh x y z w)
      (A.couple hu hh x y z w)).trans_eq (by ring))
  have h4 : B.Comp 2 (4*u) (B.freeze R) :=
    freeze_comp h2 h3 (by positivity) (by linarith) (by nlinarith [B.es])
  let E : Field X Ω Z := fun x y z => B.freeze R x y z / (4*B.η)
  have he : B.Good B.K (u*B.η⁻¹) E := by
    refine ⟨fun x _ => ((hp.meas x _).sub (A.meas hp.meas x _)).div_const _,?_,?_,fun h => (lt_irrefl _ h).elim,by simp [Lip,E,freeze]⟩
    · intro x y z
      dsimp only [E,freeze,R,Pi.sub_apply]
      rw [abs_div,abs_of_pos (by positivity : 0 < 4*B.η),div_le_one (by positivity)]
      exact (A.near h (hp.early hj).2.1 x y).trans (by linarith)
    rw [tag,ite_eq_right (lt_irrefl _)]
    intro x v I
    obtain ⟨g,gi,hg,hg'⟩ := h4 x v I
    refine ⟨fun y => (4*B.η)⁻¹*g y,gi.const_mul _,?_,?_⟩
    · rw [B.law.mul]
      exact (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (4*B.η)⁻¹)).trans_eq (by field_simp)
    intro y z
    dsimp only [E]
    rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < 4*B.η),inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hg' _ _) (by positivity)
  refine ⟨B.read E,Or.inr ⟨one_le_mul_of_one_le_of_one_le hu1
    (one_le_inv₀ hη |>.mpr B.es),Or.inr ⟨E,he,rfl⟩⟩,?_⟩
  intro x
  unfold read
  rw [← B.law.sub,← B.law.mul]
  congr 1
  ext y
  dsimp only [E,freeze,R,Pi.sub_apply]
  field_simp

end Model

end SharpMetricCotype.Book
