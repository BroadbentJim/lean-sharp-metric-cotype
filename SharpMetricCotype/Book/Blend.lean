import SharpMetricCotype.Book.Fields
noncomputable section
open Finset Enflo Real
open scoped BigOperators
namespace SharpMetricCotype.Book
open Endpoint Lower Transport MeasureTheory

variable {X Ω Z W J : Type} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
namespace Model
variable {B : Model X Ω Z W J} {P Q : Field X Ω Z} {u u' a a' m : ℝ} {j : ℕ}

variable {k : ℕ} {t : Fin k → ℝ} {F : Fin k → Field X Ω Z}

def mix (t f : Fin k → ℝ) (σ : Cube k) :=
  test (fun i => t i * f i) σ / liftCost

variable (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i ^ 2 = 1)

omit [DecidableEq J] in
include hs in
lemma mix_size {f : Fin k → ℝ} (hf : ∀ i, |f i| ≤ 1) (σ : Cube k) :
    |mix t f σ| ≤ 1 := by
  rw [mix,abs_div,abs_of_pos liftCost_pos,div_le_one liftCost_pos]
  apply product_bound
  rw [← hs]
  refine sum_le_sum fun i _ => ?_
  rw [mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [abs_le.mp (hf i)])

omit [DecidableEq J] in
include ht hs in
lemma mix_diff {f g : Fin k → ℝ} (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) (σ : Cube k) :
    |mix t f σ - mix t g σ| ≤ ∑ i, t i * |f i - g i| := by
  have h {a : Fin k → ℝ} (ha : ∀ i, |a i| ≤ 1) (i : Fin k) : |t i * a i| ≤ t i := by
    rw [abs_mul,abs_of_nonneg (ht i)]
    exact mul_le_of_le_one_right (ht i) (ha i)
  rw [mix,mix,← sub_div,abs_div,abs_of_pos liftCost_pos,div_le_iff₀ liftCost_pos,mul_comm]
  simpa only [← mul_sub,abs_mul,abs_of_nonneg (ht _)] using product_lip hs (h hf) (h hg) σ

def blend (t : Fin k → ℝ) (F : Fin k → Field X Ω Z) (σ : Cube k) : Field X Ω Z :=
  fun x y z => mix t (fun i => F i x y z) σ

lemma mix_coeff (f : Fin k → ℝ) (i : Fin k) :
    liftCost * (𝔼 σ : Cube k, sign (σ i) * mix t f σ) = t i * f i := by
  rw [← coefficient (fun i => t i * f i) i,mul_expect]
  apply expect_congr rfl
  intro σ _
  unfold mix
  have := liftCost_pos
  field_simp

omit [MeasurableSpace Ω] in
lemma blend_coeff (L : Field X Ω Z →ₗ[ℝ] (X → ℝ)) (i : Fin k) (x : X) :
    liftCost * coeff (fun σ => L (blend t F σ)) i x = t i * L (F i) x := by
  have h : liftCost • (𝔼 σ : Cube k, sign (σ i) • blend t F σ) = t i • F i := by
    ext a b c
    simp only [Pi.smul_apply,Finset.expect_apply,smul_eq_mul,blend]
    exact mix_coeff _ _
  have e := congrFun (congrArg L h) x
  have comm (g : Cube k → Field X Ω Z) : L (𝔼 σ, g σ) = 𝔼 σ, L (g σ) :=
    map_expect (L.restrictScalars ℚ≥0) _ _
  simpa only [map_smul,comm,Pi.smul_apply,Finset.expect_apply,smul_eq_mul,coeff] using e

def reading (B : Model X Ω Z W J) : Field X Ω Z →ₗ[ℝ] (X → ℝ) where
  toFun := B.read
  map_add' P Q := by ext x;exact B.law.add _ _
  map_smul' c P := by ext x;exact B.law.mul _ _

variable (hf : ∀ i, B.Good j (u*t i) (F i))
include hf in
lemma blend_meas (σ : Cube k) : Borel (blend t F σ) := by
  intro x z
  have hm (i : Fin k) : Measurable (fun y => F i x y z) := (hf i).meas x z
  unfold blend mix test factor
  fun_prop

include ht hs hf
omit ht in
lemma blend_size (σ : Cube k) (x : X) (y : Ω) (z : Z) : |blend t F σ x y z| ≤ 1 :=
  mix_size hs (fun i => (hf i).size x y z) σ

lemma blend_comp (σ : Cube k) : B.Comp (B.tag j) u (blend t F σ) := by
  intro x v I
  choose g hi hg hd using fun i => (hf i).comp x v I
  refine ⟨fun y => ∑ i, t i * g i y,
    integrable_finsetSum _ (fun i _ => (hi i).const_mul _),?_,fun y z => (mix_diff ht hs
    (fun i => (hf i).size x (B.move x v I y) z)
    (fun i => (hf i).size (B.next x v) y z) σ).trans
      (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hd i y z) (ht i))⟩
  rw [B.law.sum univ (fun i y => t i*g i y)]
  simp_rw [B.law.mul]
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg i) (ht i)).trans_eq ?_
  simp only [show ∀ i, t i * (u*t i * B.toll (B.tag j) I) =
      t i^2 * (u * B.toll (B.tag j) I) from fun _ => by ring,← sum_mul,hs,one_mul]

lemma blend_lip (σ : Cube k) (h : ∀ i, B.Lip (a*t i) (F i)) :
    B.Lip a (blend t F σ) := by
  intro x y z w
  refine (mix_diff ht hs (fun i => (hf i).size x y z)
    (fun i => (hf i).size x y w) σ).trans ?_
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i x y z w) (ht i)).trans_eq ?_
  simp only [show ∀ i, t i * (a*t i * B.d z w) =
      t i^2 * (a * B.d z w) from fun _ => by ring,← sum_mul,hs,one_mul]

omit ht in
lemma union_list (hj : j < B.K) :
    ∃ C : Finset X, (C.card : ℝ) ≤ u^2 ∧ (∀ i, B.Live C (F i)) ∧
      ∀ σ, B.Live C (blend t F σ) := by
  classical
  choose c hc hl using fun i => ((hf i).early hj).2.2
  let C := univ.biUnion c
  have live (i : Fin k) : B.Live C (F i) := by
    intro x y h
    apply hl i
    rintro ⟨a,ha,hh⟩
    exact h ⟨a,mem_biUnion.mpr ⟨i,mem_univ _,ha⟩,hh⟩
  refine ⟨C,?_,live,?_⟩
  · calc
      _ ≤ ∑ i, ((c i).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ i, (u*t i)^2 := sum_le_sum fun i _ => hc i
      _ = _ := by simp only [mul_pow,← mul_sum,hs,mul_one]
  intro σ x y h z
  simp [blend,mix,live _ x y h z,test,factor]

end Model

end SharpMetricCotype.Book
