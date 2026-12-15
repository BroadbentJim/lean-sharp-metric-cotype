import SharpMetricCotype.Endpoint.TentLaw

/-! The integer soft threshold is nonzero at at most s coordinates.
Ties at the threshold are sent to zero. -/
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

namespace Lattice
variable {I : Type} [Fintype I] (c : I → ℤ) (s : ℕ) (x y : I → ℤ)

def large (t : ℕ) := univ.filter fun i => t < (x i - c i).natAbs

lemma exists_cut : ∃ t : ℕ, (large c x t).card ≤ s := by
  let t := univ.sup fun i => (x i - c i).natAbs
  have he : large c x t = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i h
    exact (not_lt_of_ge (le_sup (f := fun i => (x i-c i).natAbs) (mem_univ i))) (mem_filter.mp h).2
  exact ⟨t,by rw [he,card_empty];omega⟩

def cut := Nat.find (exists_cut c s x)
lemma sparse : (large c x (cut c s x)).card ≤ s := Nat.find_spec (exists_cut c s x)
lemma cut_min {u : ℕ} (hu : u < cut c s x) : s < (large c x u).card :=
  lt_of_not_ge (Nat.find_min (exists_cut c s x) hu)

lemma cut_le {b : ℝ} (hb : 0 ≤ b)
    (h : (univ.filter fun i => b < dist (x i) (c i)).card ≤ s) : (cut c s x:ℝ) ≤ b := by
  by_contra! ht
  have hh : 0 < cut c s x := by exact_mod_cast (hb.trans_lt ht)
  have hm := cut_min c s x (show cut c s x - 1 < cut c s x by omega)
  apply hm.not_ge
  refine le_trans (card_le_card ?_) h
  intro i hi
  have h' := (mem_filter.mp hi).2
  have hz : cut c s x ≤ (x i - c i).natAbs := by omega
  apply mem_filter.mpr
  refine ⟨mem_univ _,ht.trans_le ?_⟩
  rw [Int.dist_eq',← Int.natCast_natAbs]
  exact_mod_cast hz

lemma cut_bound : (cut c s x:ℝ) ≤ cut c s y + dist x y := by
  apply cut_le _ _ _ (by positivity)
  refine le_trans (card_le_card ?_) (sparse c s y)
  intro i hi
  have h := (mem_filter.mp hi).2
  have hh : (cut c s y:ℝ) < dist (y i) (c i) := by
    linarith [dist_triangle (x i) (y i) (c i),dist_le_pi_dist x y i]
  rw [Int.dist_eq',← Int.natCast_natAbs] at hh
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  exact_mod_cast hh

def soft (i : I) : ℤ :=
  max (x i - cut c s x) (min (c i) (x i + cut c s x))

lemma soft_ne (i : I) (hi : soft c s x i ≠ c i) : i ∈ large c x (cut c s x) := by
  simp only [large,mem_filter,mem_univ,true_and]
  unfold soft at hi
  omega

lemma move (i : I) : dist (soft c s x i) (x i) ≤ cut c s x := by
  rw [Int.dist_eq']
  exact_mod_cast (show |soft c s x i - x i| ≤ (cut c s x:ℤ) by
    rw [abs_le];unfold soft;omega)

lemma soft_lip (i : I) :
    |(soft c s x i:ℝ) - soft c s y i| ≤ 2 * dist x y := by
  have h := dist_le_pi_dist x y i
  rw [Int.dist_eq,abs_le] at h
  have hx := cut_bound c s x y
  have hy := cut_bound c s y x
  rw [dist_comm y x] at hy
  simp only [soft,Int.cast_max,Int.cast_min,Int.cast_add,Int.cast_sub,Int.cast_natCast,abs_le]
  constructor <;> simp only [max_def,min_def] <;> split_ifs <;> linarith

lemma sparse_dist :
    Observation.disp (fun i => soft c s x i) (fun i => soft c s y i) ≤ 8*s*dist x y ^ 2 := by
  classical
  let P := large c x (cut c s x) ∪ large c y (cut c s y)
  have hp : (P.card:ℝ) ≤ 2*s := by
    exact_mod_cast (show P.card ≤ 2*s from (card_union_le _ _).trans
      ((Nat.add_le_add (sparse c s x) (sparse c s y)).trans (by omega)))
  unfold Observation.disp
  rw [← sum_subset (subset_univ P) (by
    intro i _ h
    have hl : soft c s x i = c i := by
      by_contra hn
      exact h (mem_union_left _ (soft_ne c s x i hn))
    have hr : soft c s y i = c i := by
      by_contra hn
      exact h (mem_union_right _ (soft_ne c s y i hn))
    simp [hl,hr])]
  calc
    _ ≤ ∑ _i ∈ P, (2 * dist x y)^2 := by
      refine sum_le_sum fun i _ => ?_
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (soft_lip c s x y i) 2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hp (sq_nonneg _)).trans_eq (by ring)

end Lattice

end SharpMetricCotype.Endpoint
