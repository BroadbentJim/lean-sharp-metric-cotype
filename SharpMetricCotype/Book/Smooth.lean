import SharpMetricCotype.Book.Observation
noncomputable section
open Finset Enflo Real
open scoped BigOperators
namespace SharpMetricCotype.Book
open Endpoint Lower Gaussian MeasureTheory

open Endpoint.Square Endpoint.Lattice Endpoint.Observation
variable {n b K : ℕ} [NeZero (4*b)]
namespace Schedule
variable (S : Schedule n b K)

variable {C : Finset (Position n b)}

def good (j : Fin K) (c : Position n b) (z : Grid n b) :=
  special (code c) z (S.s j) (S.τ j*b)

omit [NeZero (4*b)] in
lemma valid (j : Fin K) (c x : Position n b) (y : Air n K)
    (h : 0 < S.signal 2 c x y) : S.good j c (code x) := by
  have h1 := (Gaussian.good S.p h j).le
  refine le_trans (card_le_card ?_) h1
  intro i hi
  have h2 := (mem_filter.mp hi).2
  rw [Int.dist_eq] at h2
  exact mem_filter.mpr ⟨mem_univ _,by
    rw [offset,abs_div,abs_of_pos S.bp,lt_div_iff₀ S.bp];exact h2⟩

def weights (j : Fin K) (hc : (C.card:ℝ) ≤ (n:ℝ)^2) :
    Model.Weights S.model C (S.good j) where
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

omit [NeZero (4*b)] in
lemma radius (j : Fin K) : ∃ l : ℕ, 0 < l ∧
    80*(S.s j:ℝ) ≤ (S.M (j.val+1)/b/2)^2 * (l:ℝ)^2 ∧
    S.M j*((S.τ j*b + 2*l)/b) ≤ 2*S.η := by
  have hm := S.mesh j
  let l := ⌊S.τ j*b/2⌋₊
  have h1 : (l:ℝ) ≤ S.τ j*b/2 := Nat.floor_le (by linarith)
  have h2 : S.τ j*b/4 ≤ (l:ℝ) := by
    linarith [Nat.lt_floor_add_one (S.τ j*b/2)]
  have hb := S.bp
  have hM := S.mp (j.val+1)
  refine ⟨l,by exact_mod_cast (show (0:ℝ) < l by linarith),?_,?_⟩
  · have h : 10*Real.sqrt (S.s j) ≤ S.M (j.val+1)/b/2*l := by
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ S.M (j.val+1)),
        mul_le_mul_of_nonneg_right (S.smooth j) hb.le,
        mul_nonneg (Real.sqrt_nonneg (S.s j)) hb.le]
    have hs := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow] at hs
    linarith [Nat.cast_nonneg (α := ℝ) (S.s j)]
  have hs := S.mp j
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ S.M j),
    mul_le_mul_of_nonneg_right (S.tol j) hb.le]

lemma smoothable : S.model.CanSmooth := by
  intro i hi C hc
  let j : Fin K := ⟨i,hi⟩
  obtain ⟨l,hl,hs,hd⟩ := S.radius j
  have hm := zero_le_one.trans (S.mp (i+1))
  have ht : 0 ≤ S.τ j*b := by linarith [S.mesh j]
  exact ⟨(S.weights j hc).smoother (j := i)
    (fun c => smear (code c) hl S.bp hs hm ht) hd⟩

end Schedule

end SharpMetricCotype.Book
