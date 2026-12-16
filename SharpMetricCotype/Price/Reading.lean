import SharpMetricCotype.Price.Compare

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Endpoint
namespace Bits
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] {k s t : ℕ} {r : ℝ}

def reading (hr : 1 ≤ r) (x : S → I → UnitBit) (s : ℕ) (μ : S → ℝ) :=
  size (fun z => peak x (mass hr x μ z) s)

theorem read_seminorms (hr : 1 ≤ r) (x : S → I → UnitBit) :
    Seminorms (reading hr x) where
  nn _ _ := size_nn _
  add i μ ν := by
    have h (z : I → Bool) : mass hr x (μ+ν) z = mass hr x μ z + mass hr x ν z := by
      ext; simp [mass,mul_add]
    unfold reading
    simp_rw [h]
    exact (eu_mono (fun z => peak_nn _ _ _) (fun z => peak_add _ _ _ i)).trans (eu_add _ _)
  smul i a μ := by
    have h (z : I → Bool) : mass hr x (a • μ) z = a • mass hr x μ z := by
      ext; simp [mass,mul_left_comm]
    unfold reading
    simp_rw [h,peak_smul]
    exact eu_scale _ (abs_nonneg _)

lemma mass_signed (hr : 1 ≤ r) (x : S → I → UnitBit) (μ : Fin k → S → ℝ)
    (z : I → Bool) (σ : Cube k) :
    rademacherSum (fun i => mass hr x (μ i) z) σ = mass hr x (rademacherSum μ σ) z := by
  ext u
  simp only [mass,rademacherSum,Finset.sum_apply,mul_sum]
  apply sum_congr rfl
  intro i _
  cases σ i <;> simp [mass]

lemma main_size (hr : 1 ≤ r) (x : S → I → UnitBit) (μ : Fin k → S → ℝ) (t : ℕ) :
    size (fun z => Real.sqrt 2 * 𝔼 σ, peak x (rademacherSum (fun i => mass hr x (μ i) z) σ) t)
      ≤ Real.sqrt 2 * signed μ (reading hr x t) := by
  simp_rw [mass_signed]
  rw [eu_scale _ (by positivity)]
  exact mul_le_mul_of_nonneg_left (eu_expect
    (fun z σ => peak x (mass hr x (rademacherSum μ σ) z) t)) (by positivity)

theorem full_bound (hr : 1 ≤ r) (x : S → I → UnitBit) (μ : Fin k → S → ℝ) (s : ℕ) :
    size (fun i => reading hr x s (μ i)) ≤
      Real.sqrt 2 * signed μ (reading hr x (Fintype.card I)) := by
  unfold reading
  rw [eu_swap (fun i z => peak x (mass hr x (μ i) z) s)]
  refine le_trans ?_ (main_size hr x μ _)
  apply eu_mono (fun _ => size_nn _)
  intro z
  refine le_trans ?_ (common_bound x (fun i => mass hr x (μ i) z) (T:=univ) (by simp))
  exact eu_mono (fun _ => peak_nn _ _ _) fun i =>
    (le_peak x _ (card_le_univ (best x (mass hr x (μ i) z) s).choose)).trans_eq
      (peak_full x _)

theorem advance [Nonempty S] (hr : 1 ≤ r) (x : S → I → UnitBit) (μ : Fin k → S → ℝ)
    (ht : 0 < t) :
    size (fun i => reading hr x s (μ i)) ≤ Real.sqrt 2 * signed μ (reading hr x t) +
      (Real.sqrt 2 * (8*r*Real.sqrt ((s:ℝ)/t))) * signed μ tv := by
  unfold reading
  rw [eu_swap (fun i z => peak x (mass hr x (μ i) z) s)]
  refine (eu_mono (fun _ => size_nn _) (fun z =>
    pointwise x (fun i => mass hr x (μ i) z) ht)).trans ((eu_add _ _).trans ?_)
  refine add_le_add (main_size hr x μ _) ?_
  let v (u : S) := size (fun i => μ i u)
  have h (z : I → Bool) (u : S) :
      size (fun i => mass hr x (μ i) z u) = mass hr x v z u :=
    eu_scale _ ((bitObs.tensor I).pos _ _)
  simp_rw [h]
  rw [eu_scale _ (by positivity)]
  have h1 := (spread_size hr x v (fun _ => size_nn _)).trans
    (mul_le_mul_of_nonneg_left (point_sum μ) (by positivity))
  exact (mul_le_mul_of_nonneg_left h1
    (by positivity : 0 ≤ 4*Real.sqrt ((s:ℝ)/t))).trans_eq (by ring)

end Bits

end SharpMetricCotype.Price
