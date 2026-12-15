import SharpMetricCotype.Endpoint.Average
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

namespace Lattice
open Observation
variable {I S Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    {k l s : ℕ} {η τ M L R : ℝ}

structure Box (Z I : Type) [Fintype I] where
  z : Z → I → ℤ
  back : (I → ℤ) → Z
  contract : ∀ x y, dist (z x) (z (back y)) ≤ dist (z x) y

namespace Box
variable (P : Box Z I)

def d (x y : Z) := dist (P.z x) (P.z y)

def channel (hl : 0 < l) (c : Z) (s : ℕ) :=
  kernel hl (fun x => soft (P.z c) s (P.z x))

def output (l s : ℕ) (c : Z)
    (w : Sample l (fun x => soft (P.z c) s (P.z x))) :=
  P.back (visible l (fun x => soft (P.z c) s (P.z x)) w)

lemma price (hl : 0 < l) (c : Z) (hs : 80*(s:ℝ) ≤ (L/2)^2 * (l:ℝ)^2) (hL : 0 ≤ L)
    (x y : Z) : 2 * size ((P.channel hl c s).root x - (P.channel hl c s).root y) ≤ L * P.d x y := by
  rw [← le_div_iff₀' (by norm_num : (0:ℝ) < 2)]
  apply le_of_sq_le_sq _ (by unfold d; positivity)
  refine (kernel_dist hl (fun x => soft (P.z c) s (P.z x)) x y).trans ?_
  refine (mul_le_mul_of_nonneg_left (sparse_dist (P.z c) s (P.z x) (P.z y))
    (by positivity : 0 ≤ 10/(l:ℝ)^2)).trans ?_
  unfold d
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (l:ℝ)^2)]
  nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (dist (P.z x) (P.z y)))]

lemma proximity (hl : 0 < l) (c x : Z) (ht : 0 < τ)
    (h : disp (realPoint (P.z x)) (realPoint (P.z c)) ≤ s * τ^2)
    (w : Sample l (fun y => soft (P.z c) s (P.z y)))
    (hw : (P.channel hl c s).root x w ≠ 0) :
    P.d x (P.output l s c w) ≤ τ + 2*l := by
  let A := univ.filter fun i => τ < dist (P.z x i) (P.z c i)
  have hs : (A.card:ℝ)*τ^2 ≤ (s:ℝ)*τ^2 := by
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans (sum_le_sum ?_) (le_trans (sum_le_sum_of_subset_of_nonneg
      (subset_univ A) (fun _ _ _ => sq_nonneg _)) h)
    intro i hi
    have hg := (mem_filter.mp hi).2
    rw [Int.dist_eq] at hg
    simpa only [sq_abs,realPoint] using pow_le_pow_left₀ ht.le hg.le 2
  have hb := cut_le (P.z c) s (P.z x) ht.le
    (show A.card ≤ s by exact_mod_cast le_of_mul_le_mul_right hs (sq_pos_of_pos ht))
  refine (P.contract _ _).trans ?_
  rw [dist_pi_le_iff (by positivity : 0 ≤ τ + 2*l)]
  intro i
  refine (dist_triangle _ (soft (P.z c) s (P.z x) i) _).trans (add_le_add ?_ ?_)
  · rw [dist_comm]; exact (move _ _ _ i).trans hb
  · rw [dist_comm]
    exact kernel_support hl (fun y => soft (P.z c) s (P.z y)) x w hw i

end Box
end Lattice

end SharpMetricCotype.Endpoint
