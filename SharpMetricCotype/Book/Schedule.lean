import SharpMetricCotype.Gaussian.Statement
import SharpMetricCotype.Book.Finite
import SharpMetricCotype.Book.Lattice
noncomputable section
open Finset Enflo Real
open scoped BigOperators
namespace SharpMetricCotype.Book
open Endpoint Lower Transport MeasureTheory

open Endpoint.Square Endpoint.Lattice Endpoint.Observation
variable {n b K : ℕ}
abbrev Position (n b : ℕ) := Torus n (4*b)
abbrev Directions (n : ℕ) := Fin n → Option Bool
abbrev Air (n K : ℕ) := Fin K → Idx n → ℝ

open Gaussian

structure Schedule (n b K : ℕ) where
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
  mesh : ∀ i, 4 ≤ τ i*b
  tol : ∀ i : Fin K, M i*τ i ≤ η
  smooth : ∀ i, 100*Real.sqrt (s i) ≤ M (i.val+1)*τ i
  setup : Setup (Idx n) (Fin K) n L η (1/b) s τ (fun j => 2*r j)

namespace Schedule
variable (S : Schedule n b K)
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
def lattice (x : Position n b) := (box n b).z (code x)
def next (x : Position n b) (u : Directions n) := x + ternary (4*b) u
def offset (x c : Position n b) (i : Idx n) : ℝ := ((lattice x i:ℝ)-lattice c i)/b
def push (x : Position n b) (u : Directions n) (I : Finset (Fin K)) :=
  shift I (offset (next x u) x)

omit [NeZero (4*b)] in
lemma gap (c x : Position n b) (u : Directions n) :
    offset (next x u) c - offset x c = offset (next x u) x := by
  ext; simp [offset,← sub_div]
include S in
lemma step (x : Position n b) (u : Directions n) :
    ‖offset (next x u) x‖ ≤ 1/(b:ℝ) ∧ size (offset (next x u) x) ≤ 2 := by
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

end Schedule
end SharpMetricCotype.Book
