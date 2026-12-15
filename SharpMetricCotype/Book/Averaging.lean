import SharpMetricCotype.Book.Lift
noncomputable section
open Finset Enflo Real
open scoped BigOperators
namespace SharpMetricCotype.Book
open Endpoint Lower Transport MeasureTheory

variable {X Ω Z W J : Type} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
namespace Model
variable {B : Model X Ω Z W J} {P Q : Field X Ω Z} {u u' a a' m : ℝ} {j : ℕ}

def Lips (d : Z → Z → ℝ) (m : ℝ) (g : Z → ℝ) :=
  ∀ z w, |g z - g w| ≤ m * d z w

structure Kernel (d : Z → Z → ℝ) (m η : ℝ) (ok : Z → Prop) where
  f : (Z → ℝ) →ₗ[ℝ] (Z → ℝ)
  bound : ∀ {g u}, (∀ z, |g z| ≤ u) → ∀ z, |f g z| ≤ u
  price : ∀ {g}, (∀ z, |g z| ≤ 1) → Lips d m (f g)
  couple : ∀ {g u}, 0 ≤ u → Lips d u g → Lips d (2*u) (f g)
  near : ∀ {g u}, 0 ≤ u → Lips d u g → ∀ z, ok z → |g z - f g z| ≤ u*η

structure Weights (B : Model X Ω Z W J) (C : Finset X) (ok : X → Z → Prop) where
  w : X → Ω → X → ℝ
  measurable : ∀ x c, Measurable (fun y => w x y c)
  pos : ∀ x y c, 0 ≤ w x y c
  mass : ∀ x y, ∑ c ∈ C, w x y c ≤ 1
  full : ∀ x y, (∃ c ∈ C, B.on c x y) → ∑ c ∈ C, w x y c = 1
  good : ∀ x y c, c ∈ C → w x y c ≠ 0 → ok c (B.p x)
  osc : ∀ x v I, B.law.av (fun y =>
    ∑ c ∈ C, |w x (B.move x v I y) c - w (B.next x v) y c|) ≤ B.toll B.η I

namespace Weights
variable {C : Finset X} {ok : X → Z → Prop} (p : Weights B C ok)
    {d : ℝ} (T : ∀ c, Kernel B.d (B.M (j+1)) d (ok c))

def act : Field X Ω Z →ₗ[ℝ] Field X Ω Z where
  toFun P x y z := ∑ c ∈ C, p.w x y c * (T c).f (P x y) z
  map_add' P Q := by ext; simp [mul_add,sum_add_distrib]
  map_smul' b P := by
    ext
    simp only [Pi.smul_apply,map_smul,RingHom.id_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intros;ring

lemma convex (x : X) (y : Ω) (f : X → ℝ) (h : ∀ c ∈ C, p.w x y c ≠ 0 → |f c| ≤ a)
    (ha : 0 ≤ a) : |∑ c ∈ C, p.w x y c * f c| ≤ a := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ c ∈ C, p.w x y c * a) (sum_le_sum ?_) ?_
  · intro c hc
    by_cases hz : p.w x y c = 0
    · simp [hz]
    rw [abs_mul,abs_of_nonneg (p.pos _ _ _)]
    exact mul_le_mul_of_nonneg_left (h _ hc hz) (p.pos _ _ _)
  rw [← sum_mul]
  exact mul_le_of_le_one_left ha (p.mass _ _)

lemma opLip (hm : 0 ≤ m) (h : ∀ c x y, Lips B.d m ((T c).f (P x y))) :
    B.Lip m (p.act T P) := by
  intro x y z w
  simp only [act,LinearMap.coe_mk,AddHom.coe_mk,← sum_sub_distrib,← mul_sub]
  exact p.convex x y _ (fun c _ _ => h c x y z w) (mul_nonneg hm (B.dn _ _))

lemma weight_int (x : X) (v : W) (I : Finset J) :
    Integrable (fun y => ∑ c ∈ C, |p.w x (B.move x v I y) c - p.w (B.next x v) y c|) B.law.μ := by
  refine integrable_finsetSum _ fun c hc =>
    Ranks.bounded _ (((p.measurable x c).comp (B.moved x v I)).sub
      (p.measurable (B.next x v) c)).norm (a := 1) ?_
  have hh (x y) : p.w x y c ≤ 1 := (single_le_sum (f := p.w x y) (fun i _ => p.pos x y i) hc).trans (p.mass x y)
  intro y
  rw [abs_abs]
  exact abs_le.mpr ⟨by linarith [p.pos x (B.move x v I y) c,hh (B.next x v) y],
    by linarith [p.pos (B.next x v) y c,hh x (B.move x v I y)]⟩

include p T in
def smoother [Fintype Z] (hd : B.M j*d ≤ 2*B.η) : Smoothing B j C where
  op := p.act T
  meas := by
    intro P h x z
    have hm : Measurable (P x) := Measurable.of_eval fun i => h x i
    refine Finset.measurable_sum _ fun i _ => (p.measurable x i).mul ?_
    exact (measurable_pi_apply z).comp ((T i).f.continuous_of_finiteDimensional.measurable.comp hm)
  bound := by
    intro P h x y z
    exact p.convex x y (fun c => (T c).f (P x y) z)
      (fun c _ _ => (T c).bound (h x y) z) zero_le_one
  live := by
    intro P h x y hh z
    have hz : P x y = 0 := funext (h _ _ hh)
    simp [act,hz]
  price := by
    intro P h
    exact p.opLip T (zero_le_one.trans (B.mp _)) (fun c x y => (T c).price (h x y))
  couple := by
    intro P u hu h
    exact p.opLip T (by positivity) (fun c x y => (T c).couple hu (h x y))
  comparison := by
    intro P u hs h x v I
    obtain ⟨g,hi,hg,h'⟩ := h x v I
    refine ⟨fun y => g y + ∑ c ∈ C, |p.w x (B.move x v I y) c - p.w (B.next x v) y c|,
      hi.add (p.weight_int x v I),?_,?_⟩
    · rw [B.law.add,add_mul,one_mul]
      exact add_le_add hg (p.osc x v I)
    intro y z
    let y' := B.move x v I y
    let x' := B.next x v
    refine (abs_sub_le _ (∑ c ∈ C, p.w x y' c * (T c).f (P x' y) z) _).trans
      (add_le_add ?_ ?_)
    · simp only [act,LinearMap.coe_mk,AddHom.coe_mk,← sum_sub_distrib,y',← mul_sub]
      refine p.convex _ _ _ ?_ ((abs_nonneg _).trans (h' y z))
      intro c _ _
      exact (show |(T c).f (P x y') z - (T c).f (P x' y) z| ≤ g y by
        rw [← Pi.sub_apply,← map_sub]; exact (T c).bound (h' y) z)
    simp only [act,LinearMap.coe_mk,AddHom.coe_mk,← sum_sub_distrib,x',← sub_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ((T c).bound (hs _ _) _)
  near := by
    intro P h hl x y
    have ep := B.ep
    by_cases hh : ∃ c ∈ C, B.on c x y
    · have e : P x y (B.p x) - p.act T P x y (B.p x) =
          ∑ c ∈ C, p.w x y c * (P x y (B.p x) - (T c).f (P x y) (B.p x)) := by
        simp [act,mul_sub,sum_sub_distrib,← sum_mul,p.full x y hh]
      rw [e]
      exact p.convex _ _ _ (fun c hc hn => ((T c).near (zero_le_one.trans (B.mp _))
        (hl x y) _ (p.good _ _ _ hc hn)).trans hd) (by positivity)
    have hz : P x y = 0 := funext (h _ _ hh)
    simp [act,hz,ep.le]
end Weights

end Model

end SharpMetricCotype.Book
