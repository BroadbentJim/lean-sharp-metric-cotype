import SharpMetricCotype.Price.Extension

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

namespace Face
open Marker
variable {a p k : ℕ} [NeZero a] {K : ℝ}

theorem scalar_bound (σ : Cube k) (hp : 0 < p) (hK : 0 ≤ K)
    (f : Grid k → ℝ) (hf : LipLat f K) :
    (𝔼 d : Draws a p k, signed σ f a (lattice d)) ≤
      K * (2*a*((p:ℝ)+1)/p + Real.sqrt (((p:ℝ)+1)*k)) := by
  let _ : Nonempty (Order k) := ⟨Fintype.equivFinOfCardEq (by simp)⟩
  obtain ⟨g,hg,hr⟩ := extend a p hK f hf
  let I (e : Order k) := 𝔼 d : Draws a p k, score σ d * g (vertex σ (beforeMark e) d)
  have hi : (𝔼 e, I e) ≤ K * (2*a*((p:ℝ)+1)/p) := by
    have ha : 0 < (a:ℝ) := by exact_mod_cast NeZero.pos a
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (p:ℝ)/(4*a*(p+1)))
    dsimp only [I]
    rw [interval_identity,show (p:ℝ)/(4*a*(p+1)) * (K*(2*a*(p+1)/p)) = K/2 by
      field_simp; ring]
    apply expect_le univ_nonempty
    intro d _
    exact (le_abs_self _).trans (hg _ _ fun i => gap _ _ (d i))

  rw [← lattice_pair]
  have he (e : Order k) :
      (𝔼 d : Draws a p k, score σ d * f (lattice d)) - I e ≤
        K * Real.sqrt (((p:ℝ)+1)*k) := by
    dsimp only [I]
    rw [← expect_sub_distrib]
    calc
      _ ≤ (𝔼 d : Draws a p k, |score σ d|) * (K/2) := by
        rw [expect_mul]
        apply expect_le_expect
        intro d _
        rw [← mul_sub]
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hr d _ fun i => close _ (d i)) (abs_nonneg _)
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_right (firstMoment (a:=a) (p:=p) σ)
          (by positivity : 0 ≤ K/2) using 1
        ring
  have ht := expect_le (s:=univ) univ_nonempty (fun e _ => he e)
  rw [expect_sub_distrib,Fintype.expect_const] at ht
  linarith

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def avg {A : Type} [Fintype A] (f : A → Y) : Y :=
  (Fintype.card A : ℝ)⁻¹ • ∑ x, f x

def vectors (a p : ℕ) (F : Grid k → Y) (i : Fin k) : Y :=
  avg fun d : Draws a p k =>
    F (Function.update (lattice d) i a) - F (Function.update (lattice d) i (-a))

theorem signed_bound (σ : Cube k) (hp : 0 < p) (hK : 0 ≤ K)
    (F : Grid k → Y) (hf : LipLat F K) :
    ‖rademacherSum (vectors a p F) σ‖ ≤
      K * (2*a*((p:ℝ)+1)/p + Real.sqrt (((p:ℝ)+1)*k)) := by
  obtain ⟨L,hL,h⟩ := exists_dual_vector'' ℝ (rademacherSum (vectors a p F) σ)
  have hl : LipLat (fun z => L (F z)) K := by
    intro x y r hr hxy
    rw [← map_sub]
    exact (L.le_of_opNorm_le hL _).trans ((one_mul _).trans_le (hf x y r hr hxy))
  refine le_trans (le_of_eq ?_) (scalar_bound (a:=a) σ hp hK _ hl)
  change L _ = ‖rademacherSum (vectors a p F) σ‖ at h
  rw [← h,rademacherSum,map_sum]
  unfold signed
  rw [expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  cases σ i <;> simp [vectors,avg,sign,map_sum,expect_eq_sum_div_card,div_eq_inv_mul]
  ring

end Face

end SharpMetricCotype.Price
