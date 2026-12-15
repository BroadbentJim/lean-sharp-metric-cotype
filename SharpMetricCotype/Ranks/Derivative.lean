import SharpMetricCotype.Ranks.Taylor
noncomputable section
open Finset MeasureTheory Real
open scoped BigOperators Topology
namespace SharpMetricCotype.Ranks

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {ρ T : ℝ}

variable (hk : k+1 ≤ Fintype.card I) {x y : I → ℝ}

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Laplace μ ρ)


def patch (x y : I → ℝ) (S : Finset I) : I → ℝ := fun i => if i ∈ S then y i else x i

@[simp] lemma patch_all (x y : I → ℝ) : patch x y univ = y := by ext; simp [patch]
omit [Fintype I] in
@[simp] lemma patch_empty (x y : I → ℝ) : patch x y ∅ = x := by ext; simp [patch]

def pairing (g : I → ℝ) : (I → ℝ) →L[ℝ] ℝ :=
  ∑ i, g i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i

omit [DecidableEq I] in
lemma pairing_apply (g x : I → ℝ) : pairing g x = ∑ i, g i*x i := by
  simp [pairing]

include hμ
lemma minimum (hT : 0 ≤ T) (x : I → ℝ) :
    thermal hk μ T 0 ≤ thermal hk μ T x := by
  suffices ∀ S, thermal hk μ T 0 ≤ thermal hk μ T (patch 0 x S) by
    simpa using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    exact ih.trans (coordinate_min hk hμ hT i (by intro j hj; simp [patch,hj]) (by simp [patch,hi]))

lemma expansion (hT : 0 ≤ T) (x y : I → ℝ) (hd : 2*‖y-x‖/ρ ≤ 1) :
    |thermal hk μ T y-thermal hk μ T x - pairing (score hk μ ρ T x) (y-x)| ≤
      (Fintype.card I : ℝ)*(8*‖y-x‖/ρ * ‖y-x‖) := by
  have hp := hμ.pos
  have h (S : Finset I) (j : I) : |patch x y S j - x j| ≤ ‖y-x‖ := by
    unfold patch;split
    · exact norm_le_pi_norm (y-x) j
    simp
  suffices ∀ S : Finset I,
      |thermal hk μ T (patch x y S)-thermal hk μ T x -
        ∑ i ∈ S, score hk μ ρ T x i*(y i-x i)| ≤
        (S.card:ℝ)*(8*‖y-x‖/ρ * ‖y-x‖) by
    simpa only [patch_all,pairing_apply,Pi.sub_apply,card_univ] using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have he := coordinate_error hk hμ hT i (by intro j hj;simp [patch,hj])
      x hd (h S) (h (insert i S))
    rw [show patch x y S i = x i by simp [patch,hi],
        show patch x y (insert i S) i = y i by simp [patch]] at he
    have he' := he.trans (mul_le_mul_of_nonneg_left (show |y i-x i| ≤ ‖y-x‖
      from norm_le_pi_norm (y-x) i) (by positivity))
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,sum_insert hi,abs_le]
    constructor <;> linarith only [abs_le.mp ih,abs_le.mp he']

lemma differentiable (hT : 0 ≤ T) (x : I → ℝ) :
    HasFDerivAt (thermal hk μ T) (pairing (score hk μ ρ T x)) x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  have hp := hμ.pos
  have H : Continuous (fun y => (Fintype.card I:ℝ)*(8*‖y-x‖/ρ)) := by fun_prop
  have G : Continuous (fun y => 2*‖y-x‖/ρ) := by fun_prop
  filter_upwards [H.continuousAt.eventually (gt_mem_nhds
    (show (Fintype.card I:ℝ)*(8*‖x-x‖/ρ) < c by simpa)),
    G.continuousAt.eventually (gt_mem_nhds (show 2*‖x-x‖/ρ < 1 by simp))] with y hy hd
  simp only [Real.norm_eq_abs]
  exact (expansion hk hμ hT x y (le_of_lt hd)).trans
    (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right (le_of_lt hy) (norm_nonneg _))

lemma smooth (hT : 0 ≤ T) : ContDiff ℝ 1 (thermal hk μ T) := by
  have h (i : I) : Continuous (fun x => score hk μ ρ T x i) := by
    have hp := hμ.pos
    apply LipschitzWith.continuous (K := ⟨8/ρ,by positivity⟩)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,dist_eq_norm]
    exact (score_move hk hμ T y x i).trans_eq (by change _ = 8/ρ*_; ring)
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (differentiable hk hμ hT x).differentiableAt,?_⟩
  have hs : fderiv ℝ (thermal hk μ T) = fun x => pairing (score hk μ ρ T x) :=
    funext fun x => (differentiable hk hμ hT x).fderiv
  rw [hs]
  unfold pairing
  exact continuous_finsetSum _ (fun i _ => (h i).smul continuous_const)

end SharpMetricCotype.Ranks
