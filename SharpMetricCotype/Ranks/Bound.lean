import SharpMetricCotype.Ranks.Top
noncomputable section
open Finset MeasureTheory Real
open scoped BigOperators Topology
namespace SharpMetricCotype.Ranks

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {ρ T : ℝ}

variable (hk : k+1 ≤ Fintype.card I) {x y : I → ℝ}

lemma top_bounds (hT : 0 ≤ T) (x : I → ℝ) : 0 ≤ top hk T x ∧
    top hk T x ≤ ((k+1:ℕ):ℝ)*T := by
  refine ⟨sum_nonneg (fun i _ => le_min hT (abs_nonneg _)),?_⟩
  calc
    _ ≤ ∑ _i ∈ picks hk x, T := sum_le_sum fun _ _ => min_le_left _ _
    _ = _ := by rw [sum_const,places,nsmul_eq_mul]

def excess (a b z : ℝ) := min b (max 0 (z-a))
lemma excess_bounds {a b : ℝ} (hb : 0 ≤ b) (z : ℝ) :
    0 ≤ excess a b z ∧ excess a b z ≤ b :=
  ⟨le_min hb (le_max_left _ _),min_le_left _ _⟩

lemma top_compare (hT : 0 ≤ T) (x y : I → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    top hk T x - top hk T y ≤ ((k+1:ℕ):ℝ)*a + ∑ i, excess a T |x i-y i| := by
  refine (sub_le_sub le_rfl (top_le hk y T (places hk x))).trans ?_
  rw [top,← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ picks hk x, (a + excess a T |x i-y i|) := by
      refine sum_le_sum fun i _ => ?_
      have h := abs_le.mp (abs_abs_sub_abs_le_abs_sub (x i) (y i))
      simp only [excess,max_def,min_def]
      split_ifs <;> linarith [abs_nonneg (y i)]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,places]
      exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => (excess_bounds hT _).1))

lemma top_lip (T : ℝ) (x y : I → ℝ) :
    top hk T x-top hk T y ≤ ((k+1:ℕ):ℝ)*‖x-y‖ := by
  refine (sub_le_sub le_rfl (top_le hk y T (places hk x))).trans ?_
  rw [top,← sum_sub_distrib]
  refine le_trans (b := ∑ _i ∈ picks hk x, ‖x-y‖) (sum_le_sum ?_)
    (by rw [sum_const,nsmul_eq_mul,places])
  intro i _
  have h := (abs_abs_sub_abs_le_abs_sub (x i) (y i)).trans
    (show |x i-y i| ≤ ‖x-y‖ from norm_le_pi_norm _ _)
  simp only [min_def]
  split_ifs <;> linarith [norm_nonneg (x-y),abs_le.mp h]
lemma top_cont (T : ℝ) : Continuous (top hk T) := by
  refine LipschitzWith.continuous (K := (↑(k+1:ℕ))) (LipschitzWith.of_dist_le_mul ?_)
  intro x y
  rw [Real.dist_eq,dist_eq_norm,abs_le]
  have h := top_lip hk T y x
  rw [norm_sub_rev] at h
  have h' := top_lip hk T x y
  push_cast at *
  constructor <;> linarith [top_lip hk T x y]

lemma split_excess {u : ℝ} (hu : 0 ≤ u) (z T : ℝ) :
    min T (max |z| u) = min T u + excess u (max T u-u) z + excess u (max T u-u) (-z) := by
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h]
    simp only [excess,min_def,max_def]
    split_ifs <;> linarith
  rw [abs_of_nonpos h]
  simp only [excess,min_def,max_def]
  split_ifs <;> linarith

end SharpMetricCotype.Ranks
