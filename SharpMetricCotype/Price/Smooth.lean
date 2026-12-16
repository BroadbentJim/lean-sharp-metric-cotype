import SharpMetricCotype.Price.Faces
import SharpMetricCotype.Price.SharpOrbit

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

namespace Face
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {a p k : ℕ} {B K C q : ℝ}

theorem norm_avg {A : Type} [Fintype A] [Nonempty A] (f : A → Y)
    (hf : ∀ d, ‖f d‖ ≤ B) : ‖avg f‖ ≤ B := by
  rw [avg,norm_smul,Real.norm_of_nonneg (by positivity)]
  have h := (norm_sum_le _ f).trans (sum_le_sum (s:=univ) fun d _ => hf d)
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  rw [← div_eq_inv_mul,div_le_iff₀ (by positivity),mul_comm B]
  exact h

def smooth (a p : ℕ) (T : Flow k Y) (x : Y) (i : Fin k) :=
  avg fun d : Draws a p k => T.tr (Flow.omitAt i (lattice d)) x

variable [NeZero a]

theorem smooth_mem (T : Flow k Y) (x : Y) (i : Fin k) :
    T.hull x i (smooth a p T x i) := by
  intro Z _ _ _ L B hB
  rw [smooth, avg,map_smul,map_sum]
  exact norm_avg (fun d : Draws a p k => L (T.tr (Flow.omitAt i (lattice d)) x))
    fun d => hB _ (by simp [Flow.omitAt])

theorem smooth_dist (T : Flow k Y) (x : Y) (i : Fin k)
    (hl : LipLat (T.path x) K) : ‖smooth a p T x i - x‖ ≤ K*a := by
  let v (d : Draws a p k) := T.tr (Flow.omitAt i (lattice d)) x
  have h (d : Draws a p k) : ‖v d - x‖ ≤ K*a := by
    have hh := hl (Flow.omitAt i (lattice d)) 0 a (by positivity) (by
      intro j
      by_cases hj : j = i
      · subst j; simp [Flow.omitAt]
      · simp only [Flow.omitAt,Function.update_of_ne hj,Pi.zero_apply,
          Int.cast_zero,sub_zero,lattice]
        exact_mod_cast point_le (d j))
    simpa only [Flow.path,T.zero] using hh
  have ht := norm_avg (fun d => v d - x) h
  rw [avg,sum_sub_distrib,smul_sub,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (by positivity)] at ht
  exact ht

omit [NeZero a] in
theorem stride (T : Flow k Y) (x : Y) (i : Fin k) :
    ‖T.tr (spike i (2*a)) (smooth a p T x i) - smooth a p T x i‖ =
    ‖vectors a p (T.path x) i‖ := by
  have h (z : Grid k) (b : ℤ) : spike i b + Flow.omitAt i z = Function.update z i b := by
    ext j
    by_cases hj : j = i <;> simp [spike,Flow.omitAt,hj]
  have hs : spike i (-(a:ℤ)) + spike i (2*a) = spike i (a:ℤ) := by
    ext j
    by_cases hj : j = i <;> simp [spike,hj]; ring
  rw [← T.iso (spike i (-(a:ℤ))),map_sub,T.add,hs]
  simp only [smooth,vectors,avg,Flow.path,map_smul,map_sum,T.add,h,sum_sub_distrib,smul_sub]

theorem stride_total (T : Flow k Y) (x : Y) (hp : 0 < p) (hK : 0 ≤ K)
    (hl : LipLat (T.path x) K) (hq : 0 ≤ q) (hC : 0 ≤ C) (hc : MomentType Y q C) :
    ∑ i, ‖T.tr (spike i (2*a)) (smooth a p T x i) - smooth a p T x i‖^q ≤
      (C * (K * (2*a*((p:ℝ)+1)/p + Real.sqrt (((p:ℝ)+1)*k))))^q := by
  simp_rw [stride]
  refine (hc (vectors a p (T.path x))).trans ?_
  rw [Real.mul_rpow hC (by positivity)]
  exact mul_le_mul_of_nonneg_left (expect_le univ_nonempty (fun σ _ =>
    Real.rpow_le_rpow (norm_nonneg _) (signed_bound σ hp hK _ hl) hq)) (by positivity)

end Face

end SharpMetricCotype.Price
