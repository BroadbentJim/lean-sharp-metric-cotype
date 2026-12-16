import SharpMetricCotype.Price.Short
import SharpMetricCotype.Book.Construction

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Book Endpoint Lower Transport MeasureTheory Real Gaussian
open Endpoint.Square Endpoint.Lattice Endpoint.Observation
variable {n b K : ℕ}
structure Agenda (n b K : ℕ) where
  L : ℝ
  η : ℝ
  M : ℕ → ℝ
  τ : Fin K → ℝ
  r : Fin K → ℝ
  s : Fin K → ℕ
  npos : 1 ≤ (n:ℝ)
  bpos : 1 ≤ (b:ℝ)
  grid : (n:ℝ) ≤ (b:ℝ)^2
  ep : 0 < η
  es : η ≤ 1
  mp : ∀ i, 1 ≤ M i
  mono : ∀ i ≤ K, M i ≤ M K
  setup : Setup (Idx n) (Fin K) n L η (1/b) s τ (fun j => 2*r j)

namespace Agenda
variable (S : Agenda n b K)
include S in
lemma bp : 0 < (b:ℝ) := zero_lt_one.trans_le S.bpos
lemma lp : 0 < S.L := S.setup.lp
lemma rp (i : Fin K) : 0 < S.r i := by linarith [S.setup.spread i]

def D (i : Fin K) := S.L^2/S.τ i
def cost (i : Fin K) := 1/S.r i
def p (i : Fin K) : Score (Idx n) (S.s i) S.L (S.τ i) := Classical.choice (S.setup.family i)
def μ := law (Idx n) (fun j => 2*S.r j)
instance prob : IsProbabilityMeasure S.μ := lawProb _ _
def avg := Average.ofLaw S.μ

variable [NeZero (4*b)]

open Book.Schedule
include S in
lemma step (x : Position n b) (u : Directions n) :
    ‖offset (next x u) x‖ ≤ 1/(b:ℝ) ∧ Endpoint.size (offset (next x u) x) ≤ 2 := by
  have hb := S.bp
  have h (i : Idx n) : |offset (next x u) x i| ≤ 1/b := by
    rw [offset,abs_div,abs_of_pos hb]
    refine div_le_div_of_nonneg_right ?_ hb.le
    have h := (dist_le_pi_dist (lattice (next x u)) (lattice x) i).trans (Square.short x u)
    rw [Int.dist_eq] at h
    exact h
  refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).mpr h,size_le (by norm_num) ?_⟩
  calc
    _ ≤ ∑ _i : Idx n, (1/(b:ℝ))^2 := sum_le_sum fun i _ => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ ≤ 2^2 := by
      simp [Idx]
      field_simp
      nlinarith [S.grid]

def signal (u : ℝ) (c x : Position n b) := Gaussian.height S.p u (offset x c)

omit [NeZero (4*b)] in
lemma measurable (u : ℝ) (c x : Position n b) : Measurable (S.signal u c x) :=
  (measurable_height S.p u).comp ((measurable_const (a := offset x c)).prodMk measurable_id)
omit [NeZero (4*b)] in
lemma range (u : ℝ) (c x : Position n b) (y : Air n K) :
    S.signal u c x y ∈ Set.Icc (0:ℝ) 1 := height_range _ _ _ _
omit [NeZero (4*b)] in
lemma self (c : Position n b) (y : Air n K) : S.signal 1 c c y = 1 := by
  rw [signal,show offset c c = 0 by ext;simp [offset]]
  exact height_zero _ le_rfl _

def model : Model (Position n b) (Air n K) (Grid n b)
    (Directions n) (Fin K) where
  p := code
  d x y := (box n b).d x y / b
  dn _ _ := div_nonneg dist_nonneg S.bp.le
  next := next
  Δ := 1/b
  dp := one_div_pos.mpr S.bp
  short x u := by
    rw [Box.d,dist_comm]
    exact div_le_div_of_nonneg_right (Square.short x u) S.bp.le
  η := S.η
  ep := S.ep
  es := S.es
  D := S.D
  Dp i := div_pos (pow_pos S.lp _) (S.setup.radius i).1
  U := n
  up := S.npos
  K := K
  M := S.M
  mp := S.mp
  law := S.avg
  move := push
  moved _ _ _ := (shift_cont _ _).measurable
  on c x y := S.signal 2 c x y = 1

lemma translated : S.model.Translates S.cost := by
  intro x v I g hm hg
  have h := S.step x v
  have hi := Ranks.bounded S.avg.μ hm hg
  have hi' := Ranks.bounded S.avg.μ (hm.comp (shift_cont I (offset (next x v) x)).measurable)
    (fun y => hg (shift I (offset (next x v) x) y))
  change |S.avg.av (fun y => g (push x v I y))-S.avg.av g| ≤ _
  change Integrable (fun y => g (push x v I y)) S.avg.μ at hi'
  rw [S.avg.eq hi',S.avg.eq hi]
  exact translate S.r S.rp I _ h.2 g hm hg


variable {C : Finset (Position n b)}
lemma oscillation (hc : (C.card:ℝ) ≤ (n:ℝ)^2) (hn : C.Nonempty)
    (x : Position n b) (v : Directions n) (I : Finset (Fin K)) {u : ℝ} (hu : u ≤ 2) :
    S.L^2*(∫ y, ⨆ c : C, |S.signal u c.val x (push x v I y) -
      S.signal u c.val (next x v) y| ∂S.μ) ≤ 12*S.model.toll S.η I := by
  have he (c : Position n b) : offset (next x v) c = offset x c + offset (next x v) x := by
    rw [← gap c x v];abel
  have H := S.setup.estimate S.p I (offset x) _ (S.step x v).1 (S.step x v).2 hu C hn hc
  simp_rw [← he] at H
  exact H

def weight (C : Finset (Position n b)) (x : Position n b) (y : Air n K) (c : Position n b) :=
  (S.signal 2 c x y)^S.L / Powers.den S.L (fun z : C => S.signal 2 z.val x y)

omit [NeZero (4*b)] in
lemma hm (C : Finset (Position n b)) (x c : Position n b) :
    Measurable (fun y => S.weight C x y c) := by
  have h (c) := S.measurable 2 c x
  unfold weight Powers.den Powers.mass
  fun_prop

lemma variation (hc : (C.card:ℝ) ≤ (n:ℝ)^2)
    (x : Position n b) (v : Directions n) (I : Finset (Fin K)) :
    S.avg.av (fun y => ∑ c ∈ C, |S.weight C x (push x v I y) c -
      S.weight C (next x v) y c|) ≤ S.model.toll S.η I := by
  rcases C.eq_empty_or_nonempty with he|hn
  · rw [he]
    simp only [sum_empty,S.avg.const]
    exact S.model.toll_nn S.ep.le I
  let _ : Nonempty C := hn.to_subtype
  let f : Air n K → C → ℝ := fun y c => S.signal 2 c.val x (push x v I y)
  let g : Air n K → C → ℝ := fun y c => S.signal 2 c.val (next x v) y
  have hf (c : C) : Measurable (fun y => f y c) :=
    (S.measurable _ _ _).comp (shift_cont _ _).measurable
  have hg (c : C) : Measurable (fun y => g y c) := S.measurable _ _ _
  have fp (y c) : f y c ∈ Set.Icc (0:ℝ) 1 := S.range _ _ _ _
  have gp (y c) : g y c ∈ Set.Icc (0:ℝ) 1 := S.range _ _ _ _
  have hc' : (Fintype.card C:ℝ) ≤ exp (2*S.L) := by
    rw [Fintype.card_coe,two_mul,exp_add,← sq]
    exact hc.trans (pow_le_pow_left₀ (by positivity) (by linarith [S.setup.log]) _)
  simp_rw [← Finset.sum_attach C]
  change S.avg.av (fun y => ∑ i : C, |Powers.wt S.L (f y) i -
    Powers.wt S.L (g y) i|) ≤ _
  rw [S.avg.eq (Powers.variation_int S.L hf hg (fun y i => (fp y i).1) (fun y i => (gp y i).1))]
  exact Powers.choice S.setup.large hc' hf hg fp gp (S.oscillation hc hn x v I le_rfl)


def coord (z : Grid n b) (i : Idx n) := ((box n b).z z i : ℝ)/b

lemma valid (j : Fin K) (c x : Position n b) (y : Air n K)
    (h : 0 < S.signal 2 c x y) :
    Projected.valid S.model coord (S.τ j) (S.s j) c (code x) := by
  have h1 := (Gaussian.good S.p h j).le
  refine le_trans (card_le_card ?_) h1
  intro i hi
  have h2 := (mem_filter.mp hi).2
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  change S.τ j < |coord (code x) i - coord (code c) i| at h2
  rw [coord,coord,← sub_div] at h2
  exact h2

def weights (j : Fin K) (hc : (C.card:ℝ) ≤ (n:ℝ)^2) :
    Model.Weights S.model C (Projected.valid S.model coord (S.τ j) (S.s j)) where
  w := S.weight C
  measurable := S.hm C
  pos x y c := div_nonneg (Real.rpow_nonneg (S.range _ _ _ _).1 _) (Powers.dp _ _).le
  mass := by
    intro x y
    rw [← Finset.sum_attach C]
    exact Powers.total_le S.L (fun z : C => S.signal 2 z.val x y)
  full := by
    rintro x y ⟨c,hc,he⟩
    rw [← Finset.sum_attach C]
    exact Powers.total_eq S.L (f := fun z : C => S.signal 2 z.val x y)
      (fun _ => (S.range _ _ _ _).1) (i := ⟨c,hc⟩) he
  good := by
    intro x y c _ hn
    apply S.valid j c x y
    by_contra! hz
    apply hn
    rw [weight,le_antisymm hz (S.range _ _ _ _).1,Real.zero_rpow S.lp.ne',zero_div]
  osc := S.variation hc


lemma witness (c x : Position n b) (v : Directions n) (I : Finset (Fin K)) :
    let f := fun y => |S.signal 1 c x (push x v I y) - S.signal 1 c (next x v) y|
    Integrable f S.avg.μ ∧ S.avg.av f ≤ S.model.toll S.η I := by
  classical
  intro f
  have hi : Integrable f S.avg.μ := by
    refine Ranks.bounded S.avg.μ (((S.measurable 1 c x).comp
      (shift_cont I (offset (next x v) x)).measurable).sub
        (S.measurable 1 c (next x v))).norm (a := 1) ?_
    intro y
    change |(|S.signal 1 c x (push x v I y) - S.signal 1 c (next x v) y|)| ≤ 1
    rw [abs_abs]
    have h1 := S.range 1 c x (push x v I y)
    have h2 := S.range 1 c (next x v) y
    exact abs_le.mpr ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩
  refine ⟨hi,?_⟩
  rw [S.avg.eq hi]
  have hc : (({c} : Finset _).card:ℝ) ≤ (n:ℝ)^2 := by
    simp only [card_singleton,Nat.cast_one]
    exact one_le_pow₀ S.npos
  have h := S.oscillation hc (singleton_nonempty _) x v I (u := 1) (by norm_num)
  have he (y : Air n K) :
      (⨆ z : (↑({c} : Finset _) : Type), |S.signal 1 z.val x (push x v I y) -
        S.signal 1 z.val (next x v) y|) = f y := by
    let _ : Nonempty (↑({c} : Finset _) : Type) := ⟨⟨c,mem_singleton_self _⟩⟩
    simp [f]
  simp_rw [he] at h
  have hn : 0 ≤ ∫ y, f y ∂S.μ := integral_nonneg (fun _ => abs_nonneg _)
  have hl : 12 ≤ S.L^2 := by nlinarith [S.setup.large]
  change (∫ y, f y ∂S.μ) ≤ _
  linarith only [h,mul_le_mul_of_nonneg_right hl hn]



lemma steps : Projected.Steps S.model coord := by
  intro x v i
  have h := (norm_le_pi_norm (offset (next x v) x) i).trans (S.step x v).1
  rw [Real.norm_eq_abs] at h
  change |coord (code (next x v)) i - coord (code x) i| ≤ 1/(b:ℝ)
  rw [coord,coord,← sub_div]
  exact h

end Agenda

end SharpMetricCotype.Price
