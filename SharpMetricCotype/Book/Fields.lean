import SharpMetricCotype.Book.Average
noncomputable section
open Finset Enflo Real
open scoped BigOperators
namespace SharpMetricCotype.Book
open Endpoint Lower Transport MeasureTheory

abbrev Field (X Ω Z : Type) := X → Ω → Z → ℝ

structure Model (X Ω Z W J : Type) [MeasurableSpace Ω] [Fintype J] where
  p : X → Z
  d : Z → Z → ℝ
  dn : ∀ z z', 0 ≤ d z z'
  next : X → W → X
  Δ : ℝ
  dp : 0 < Δ
  short : ∀ x v, d (p x) (p (next x v)) ≤ Δ
  η : ℝ
  ep : 0 < η
  es : η ≤ 1
  D : J → ℝ
  Dp : ∀ i, 0 < D i
  U : ℝ
  up : 1 ≤ U
  K : ℕ
  M : ℕ → ℝ
  mp : ∀ j, 1 ≤ M j
  law : Average Ω
  move : X → W → Finset J → Ω → Ω
  moved : ∀ x v I, Measurable (move x v I)
  on : X → X → Ω → Prop

variable {X Ω Z W J : Type} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
namespace Model
variable (B : Model X Ω Z W J) {P Q : Field X Ω Z} {u u' a a' m : ℝ} {j : ℕ}

def toll (a : ℝ) (I : Finset J) := B.Δ * (a + ∑ i ∈ Iᶜ, B.D i)

lemma toll_nn (ha : 0 ≤ a) (I : Finset J) : 0 ≤ B.toll a I :=
  mul_nonneg B.dp.le (add_nonneg ha (sum_nonneg fun i _ => (B.Dp i).le))

def Comp (a u : ℝ) (P : Field X Ω Z) :=
  ∀ x v I, ∃ g : Ω → ℝ, Integrable g B.law.μ ∧ B.law.av g ≤ u * B.toll a I ∧
    ∀ y z, |P x (B.move x v I y) z - P (B.next x v) y z| ≤ g y

def Lip (m : ℝ) (P : Field X Ω Z) :=
  ∀ x y z z', |P x y z - P x y z'| ≤ m * B.d z z'

def Live (C : Finset X) (P : Field X Ω Z) :=
  ∀ x y, (¬∃ c ∈ C, B.on c x y) → ∀ z, P x y z = 0

def read (P : Field X Ω Z) (x : X) := B.law.av (fun y => P x y (B.p x))

def tag (j : ℕ) := if j < B.K then B.η else 2
omit [DecidableEq J] in
lemma tag_pos (j : ℕ) : 0 < B.tag j := by unfold tag;split;exact B.ep;norm_num

def Borel (P : Field X Ω Z) := ∀ x z, Measurable (fun y => P x y z)

structure Good (j : ℕ) (u : ℝ) (P : Field X Ω Z) : Prop where
  meas : Borel P
  size : ∀ x y z, |P x y z| ≤ 1
  comp : B.Comp (B.tag j) u P
  early : j < B.K → B.Lip u P ∧ B.Lip (B.M j) P ∧
    ∃ C : Finset X, (C.card : ℝ) ≤ u^2 ∧ B.Live C P
  late : B.K ≤ j → B.Lip 0 P

variable {B}
lemma Comp.mono (h : B.Comp a u P) (ha : 0 ≤ a) (hu : u ≤ u') : B.Comp a u' P := by
  intro x v I
  obtain ⟨g,hi,hg,h⟩ := h x v I
  exact ⟨g,hi,hg.trans (mul_le_mul_of_nonneg_right hu (B.toll_nn ha I)),h⟩

omit [DecidableEq J] in
lemma Lip.mono (h : B.Lip u P) (hu : u ≤ u') : B.Lip u' P :=
  fun x y z w => (h x y z w).trans (mul_le_mul_of_nonneg_right hu (B.dn z w))

lemma Good.mono (h : B.Good j u P) (hu : 0 ≤ u) (hu' : u ≤ u') : B.Good j u' P := by
  refine ⟨h.meas,h.size,h.comp.mono (B.tag_pos j).le hu',?_,h.late⟩
  intro hj
  obtain ⟨h1,h2,C,hc,h3⟩ := h.early hj
  exact ⟨h1.mono hu',h2,C,hc.trans (by gcongr),h3⟩

lemma Good.neg (h : B.Good j u P) : B.Good j u (-P) := by
  have neg {m} (h : B.Lip m P) : B.Lip m (-P) := by
    intro x y z w; simpa only [Pi.neg_apply,neg_sub_neg,abs_sub_comm] using h x y z w
  refine ⟨fun x z => (h.meas x z).neg,by simpa using h.size,?_,?_,fun hj => neg (h.late hj)⟩
  · intro x v I
    obtain ⟨g,hi,hg,h'⟩ := h.comp x v I
    exact ⟨g,hi,hg,fun y z => by simpa only [Pi.neg_apply,neg_sub_neg,abs_sub_comm] using h' y z⟩
  intro hj
  obtain ⟨h1,h2,C,hc,h3⟩ := h.early hj
  exact ⟨neg h1,neg h2,C,hc,fun x y hh z => by simp [h3 x y hh z]⟩

lemma good_zero (B : Model X Ω Z W J) (j : ℕ) (hu : 0 ≤ u) : B.Good j u 0 := by
  have l (m : ℝ) (hm : 0 ≤ m) : B.Lip m 0 :=
    fun x y z w => by simpa using mul_nonneg hm (B.dn z w)
  refine ⟨fun _ _ => measurable_const,by simp,?_,fun _ => ⟨l _ hu,l _ (zero_le_one.trans (B.mp j)),∅,by simp [sq_nonneg],?_⟩,
    fun _ => l _ le_rfl⟩
  · intro x v I
    exact ⟨0,integrable_zero _ _ _,by rw [map_zero]; exact mul_nonneg hu (B.toll_nn (B.tag_pos j).le I),by simp⟩
  simp [Live]

lemma Good.read_bound (h : B.Good j u P) (x : X) : |B.read P x| ≤ 1 :=
  B.law.bound (h.meas x _) (fun y => h.size x y _)

variable (B)
def tests (j : ℕ) (u : ℝ) : Tests X where
  ok f := f = 0 ∨ 1 ≤ u ∧ ((B.U ≤ u ∧ ∀ x, |f x| ≤ 1) ∨
    ∃ P, B.Good j u P ∧ f = B.read P)
  zero := Or.inl rfl
  neg := by
    rintro f (rfl|⟨hu,(⟨h,hf⟩|⟨P,hP,rfl⟩)⟩)
    · simp
    · exact Or.inr ⟨hu,Or.inl ⟨h,by simpa using hf⟩⟩
    exact Or.inr ⟨hu,Or.inr ⟨-P,hP.neg,by ext x; exact (map_neg B.law.av _).symm⟩⟩
  bound := by
    rintro f (rfl|⟨hu,(⟨h,hf⟩|⟨P,hP,rfl⟩)⟩)
    · simp
    · exact hf
    exact hP.read_bound

def raw (j : ℕ) : Profile X where
  test := B.tests j
  off := by intro u f hu h;exact h.resolve_right (fun h => hu.not_ge h.1)
  mono := by
    rintro u v f huv (h|⟨hu,(⟨h,hf⟩|⟨P,hP,rfl⟩)⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hu.trans huv,Or.inl ⟨h.trans huv,hf⟩⟩
    exact Or.inr ⟨hu.trans huv,Or.inr ⟨P,hP.mono (zero_le_one.trans hu) huv,rfl⟩⟩

def tower (j : ℕ) := B.raw (min j B.K)

lemma realize {f} (hu : 0 ≤ u) (hs : u < B.U) (h : ((B.raw j).test u).ok f) :
    ∃ P, B.Good j u P ∧ f = B.read P ∧ (u < 1 → P = 0) := by
  rcases h with rfl|⟨ht,(⟨hh,_⟩|⟨P,h,hf⟩)⟩
  · exact ⟨0,B.good_zero j hu,by ext;exact (map_zero B.law.av).symm,fun _ => rfl⟩
  · exact (hs.not_ge hh).elim
  exact ⟨P,h,hf,fun h => (h.not_ge ht).elim⟩

end Model

end SharpMetricCotype.Book
