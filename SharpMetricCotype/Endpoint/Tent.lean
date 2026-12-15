import SharpMetricCotype.Endpoint.Covariance
import Mathlib.Data.Int.Interval

/-! Squared lattice tents. A central subinterval suffices for the lower
bound on mass. The pointwise Lipschitz estimate is summed on two supports. -/
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

namespace Tent
def sites (k : ℕ) (x : ℤ) := Icc (x-2*k) (x+2*k)
def amp (k : ℕ) (z : ℤ) : ℝ := max 0 (2*(k:ℝ)-|(z:ℝ)|)
def energy (k : ℕ) := ∑ z ∈ sites k 0, amp k z ^ 2

variable {k : ℕ} {x y : ℤ} {F : Finset ℤ}
lemma amp_nn (k : ℕ) (z : ℤ) : 0 ≤ amp k z := le_max_left _ _

lemma outside (h : y ∉ sites k x) : amp k (y-x) = 0 := by
  simp only [sites,mem_Icc] at h
  have hi : 2*(k:ℤ) ≤ |y-x| := by
    have hu := abs_le.mp (le_refl |y-x|)
    omega
  unfold amp
  apply max_eq_left
  rw [sub_nonpos]
  exact_mod_cast hi

lemma card (k : ℕ) (x : ℤ) : (sites k x).card = 4*k+1 := by
  rw [sites,Int.card_Icc]
  omega

lemma translate (h : sites k x ⊆ F) (g : ℤ → ℝ) :
    ∑ y ∈ F, g (y-x) * amp k (y-x)^2 = ∑ z ∈ sites k 0, g z * amp k z^2 := by
  rw [← sum_subset h (show ∀ i ∈ F, i ∉ sites k x → g (i-x)*amp k (i-x)^2 = 0
    from fun i _ hi => by rw [outside hi];ring)]
  refine sum_bij (fun i _ => i-x) ?_ ?_ ?_ (by intros; rfl)
  · simp only [sites,mem_Icc]; intros; omega
  · intros; omega
  · intro j hj
    refine ⟨j+x,?_,by omega⟩
    simp only [sites,mem_Icc] at *
    omega

lemma mass (h : sites k x ⊆ F) : ∑ y ∈ F, amp k (y-x)^2 = energy k := by
  simpa only [one_mul,energy] using translate h (fun _ => 1)

lemma mean (h : sites k x ⊆ F) :
    ∑ y ∈ F, ((y:ℝ)-x) * amp k (y-x)^2 = 0 := by
  simp_rw [← Int.cast_sub]
  rw [translate h (fun z => (z:ℝ))]
  let g (z : ℤ) := (z:ℝ)*amp k z ^ 2
  suffices ∑ z ∈ sites k 0, g z = - ∑ z ∈ sites k 0, g z by
    change ∑ z ∈ sites k 0, g z = 0
    linarith
  rw [← sum_neg_distrib]
  refine sum_bij (fun i _ => -i) ?_ ?_ ?_ ?_
  · simp only [sites,mem_Icc]; intros; omega
  · intros; omega
  · intro j hj
    refine ⟨-j,?_,by omega⟩
    simp only [sites,mem_Icc] at *
    omega
  intro i _
  simp [g,amp]

lemma lower (k : ℕ) : (k:ℝ)^3 ≤ energy k := by
  let P := Icc (0:ℤ) k
  have hP : P ⊆ sites k 0 := by
    intro j hj
    simp only [P,sites,mem_Icc] at *
    omega
  have he : P.card = k+1 := by rw [show P = Icc (0:ℤ) k from rfl,Int.card_Icc]; omega
  calc
    _ ≤ ∑ _z ∈ P, (k:ℝ)^2 := by
      rw [sum_const,nsmul_eq_mul,he,Nat.cast_add,Nat.cast_one]; nlinarith [sq_nonneg (k:ℝ)]
    _ ≤ ∑ z ∈ P, amp k z ^2 := by
      refine sum_le_sum fun z hz => pow_le_pow_left₀ (by positivity) ?_ _
      apply le_max_of_le_right
      have hu : |(z:ℝ)| ≤ k := by
        exact_mod_cast (show |z| ≤ (k:ℤ) by simp only [P,mem_Icc] at hz;rw [abs_of_nonneg hz.1];omega)
      linarith
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hP fun _ _ _ => sq_nonneg _

lemma energy_pos (hk : 0 < k) : 0 < energy k := lt_of_lt_of_le (by positivity) (lower k)

lemma lip (k : ℕ) (x y : ℤ) : |amp k x - amp k y| ≤ |(x:ℝ)-y| := by
  have h := abs_le.mp (abs_abs_sub_abs_le_abs_sub (x:ℝ) (y:ℝ))
  unfold amp
  rw [abs_le]
  simp only [max_def]
  split_ifs <;> constructor <;> linarith [abs_nonneg ((x:ℝ)-y)]

end Tent

end SharpMetricCotype.Endpoint
