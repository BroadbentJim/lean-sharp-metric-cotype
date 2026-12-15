import SharpMetricCotype.Endpoint.Square
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

namespace Square
open Observation
variable {Ω : Type} [Fintype Ω] {n b : ℕ} [NeZero (4*b)]

lemma reader (B : Observation (Torus n (4*b)) Ω)
    (x : Torus n (4*b)) (j : Fin n) :
    ∃ f, (B.tests code (box n b).d (1/b)).ok f ∧
      1 ≤ f x - f (x+axis (4*b) j) := by
  have hb := NeZero.pos (4*b)
  have hp : 0 < (b:ℝ) := by exact_mod_cast (by omega : 0 < b)
  let y := x+axis (4*b) j
  obtain ⟨k,hk⟩ := opp (x j)
  let i : Idx n := (j,k)
  let v (z : Grid n b) : ℝ := (z i).val
  have hv (z : Grid n b) : v z ∈ Set.Icc (0:ℝ) b := by
    unfold v
    constructor
    · exact_mod_cast (mem_Icc.mp (z i).property).1
    · exact_mod_cast (mem_Icc.mp (z i).property).2
  have he : |v (code x) - v (code y)| = b := by
    unfold v y i code
    simp only [Pi.add_apply,axis,Pi.single_eq_same]
    exact_mod_cast hk
  let g (z : Grid n b) := |v z - v (code y)| / b
  apply B.long_reading x y g
  · intro z
    unfold g
    rw [abs_of_nonneg (by positivity : 0 ≤ |v z - v (code y)| / b)]
    rw [div_le_one hp,abs_le]
    constructor <;> linarith [(hv z).1,(hv z).2,(hv (code y)).1,(hv (code y)).2]
  · intro a d
    unfold g
    rw [← sub_div,abs_div,abs_of_pos hp,one_div,inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hp.le
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
    exact dist_le_pi_dist ((box n b).z a) ((box n b).z d) i
  · unfold g;rw [he,div_self hp.ne']
  · simp [g]

lemma disp_short (x : Torus n (4*b)) (u : Fin n → Option Bool) :
    disp (Lattice.realPoint ((box n b).z (code (x+ternary (4*b) u))))
      (Lattice.realPoint ((box n b).z (code x))) ≤ 2*(n:ℝ) := by
  calc
    _ ≤ ∑ _i : Idx n, (1:ℝ)^2 := by
      refine sum_le_sum fun i _ => ?_
      have h := (dist_le_pi_dist ((box n b).z (code (x+ternary (4*b) u)))
        ((box n b).z (code x)) i).trans (short x u)
      rw [Int.dist_eq] at h
      simpa only [sq_abs,Lattice.realPoint] using pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = _ := by simp [Idx,mul_comm]

end Square

end SharpMetricCotype.Endpoint
