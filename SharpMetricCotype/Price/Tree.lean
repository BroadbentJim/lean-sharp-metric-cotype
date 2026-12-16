import SharpMetricCotype.Price.Far
import SharpMetricCotype.Price.Reduction

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Book Endpoint Lower MeasureTheory Noise Projected

theorem separated {X : Type} [Fintype X] {P : Profile X} {α U : ℝ} (ha : 0 < α)
    (hu : 0 < U) (h : ∀ u, U ≤ u → ∀ f, (∀ x, |f x| ≤ 1) → (P.test u).ok f) :
    Auxiliary (P.level α) := by
  have hh := Profile.seminorms (fun _ => P) ha
  refine ⟨hh.nn 0,hh.add 0,hh.smul 0,?_⟩
  intro μ hz
  ext x
  have ht := integral_mono_ae ((tail_int ha hu).mul_const |μ x|) (P.integrable ha μ)
  rw [integral_mul_const] at ht
  have hp : mass α (tail U) * |μ x| ≤ P.level α μ := by
    apply ht
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with u hu'
    rw [mul_assoc,tail]
    apply mul_le_mul_of_nonneg_left _ (density_nn _ hu')
    split
    · rename_i hu''
      have he := (P.test u).abs_le (μ:=μ) (h _ hu'' (delta x) (by
        intro y; unfold delta; split <;> norm_num))
      have ee : pair μ (delta x) = μ x := by
        unfold pair
        rw [sum_eq_single x]
        · simp [delta]
        · intro y _ hy
          simp [delta,hy]
        · simp
      rw [ee] at he
      rw [one_mul]
      exact he
    rw [zero_mul]
    exact (P.test u).nonneg μ
  rw [tail_mass ha hu,hz] at hp
  exact abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hp (by positivity)) (abs_nonneg _))

namespace Agenda
variable {n b K : ℕ} [NeZero (4*b)] (S : Agenda n b K) {L q C l w : ℝ}

def radiusAt (i : ℕ) := if h : i < K then S.τ ⟨i,h⟩ else 1

omit [NeZero (4*b)] in
lemma positive (i : ℕ) : 0 < S.radiusAt i := by
  unfold radiusAt
  split
  · exact (S.setup.radius _).1
  exact zero_lt_one

def tree (hl : 2 < L) : (j : ℕ) → Channel (L^j)
  | 0 => leaf
  | j+1 => double (tree hl j) (pow_nonneg (by linarith) _) hl (S.positive j)

def prof (hl : 2 < L) (j : ℕ) := raw S.model coord (S.tree hl j) j
def levels (hl : 2 < L) (α : ℝ) (j : ℕ) := (S.prof hl j).level α
def aux (α : ℝ) := (S.model.raw K).level α

lemma definite {α : ℝ} (ha : 0 < α) : Auxiliary (S.aux α) :=
  separated ha (zero_lt_one.trans_le S.model.up) fun _ h _ hf =>
    Or.inr ⟨S.model.up.trans h,Or.inl ⟨h,hf⟩⟩

structure Ready (L : ℝ) : Prop where
  smooth : ∀ j : Fin K, L^j.val * L * Real.sqrt (S.s j) ≤ S.M (j.val+1)
  jump : ∀ j : Fin K, 2/S.τ j ≤ S.M (j.val+1)
  small : ∀ j : Fin K, S.M j*(2*Grids.factor L*S.τ j) ≤ S.η

def loss (L : ℝ) (K : ℕ) := 2*K+3+L^K+L^K*L

lemma advance (hl : 2 < L) (h : S.Ready L) {j : ℕ} (hj : j < K) {u : ℝ} (hu : 0 < u) :
    Profile.Lift (S.prof hl j) (S.prof hl (j+1)) (S.model.raw K)
      liftCost S.η (loss L K/S.η) u := by
  have hp' : 0 < L := by linarith
  have hL : 1 ≤ L := by linarith
  have hd : 2*(j:ℝ)+3+L^j+L^j*L ≤ loss L K := by
    unfold loss
    have hp := pow_le_pow_right₀ hL hj.le
    have := zero_le_one.trans hL
    gcongr
  unfold prof
  rw [tree]
  refine Projected.lift (by positivity) hl _ hd hj S.steps ?_ hu
  intro T ht
  let i : Fin K := ⟨j,hj⟩
  rw [show S.radiusAt j = S.τ i by simp [radiusAt,hj,i]]
  exact ⟨⟨by positivity,hl,(S.setup.radius i).1,S.s i,h.smooth i,h.jump i,h.small i,S.weights i ht⟩⟩
end Agenda

end SharpMetricCotype.Price
