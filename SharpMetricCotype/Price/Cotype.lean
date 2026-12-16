import SharpMetricCotype.Price.Bundle

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Endpoint
variable {S : Type} [Fintype S] {k K : ℕ} {q r w C A : ℝ} {V : (S → ℝ) → ℝ}
    {N : ℕ → (S → ℝ) → ℝ}

theorem signed_pool (μ : Fin k → S → ℝ) :
    signed μ (total r w K N V) =
      pool r K (fun i => signed μ (N i)) + w * signed μ V := by
  simp only [signed,total,pool,expect_add_distrib,expect_sum_comm,mul_expect]

omit [Fintype S] in
theorem weighted_pool (q : ℝ) (t : Fin k → ℝ) (μ : Fin k → S → ℝ) :
    weighted q t μ (total r w K N V) =
      pool r K (fun i => weighted q t μ (N i)) + w * weighted q t μ V := by
  simp only [weighted,total,pool,mul_add,mul_sum,sum_add_distrib]
  rw [sum_comm (s:=univ) (t:=range K)]
  congr 1
  · congr 1
    · exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
    · exact sum_congr rfl fun i _ => by ring
  · exact sum_congr rfl fun i _ => by ring

theorem pool_cotype {err : ℕ → ℝ} (hq : 2 ≤ q)
    (hr : 0 < r) (hr' : r < 1) (hC : 0 ≤ C) (hA : A = C*r)
    (hw : 0 ≤ w) (h : Seminorms N) (v : Auxiliary V)
    (budget : (∑ i ∈ range K, r^i * err i) + w*A ≤ C*w)
    (μ : Fin k → S → ℝ)
    (aux : ∀ t : Fin k → ℝ, (∀ i, 0 ≤ t i) → ∑ i, t i ^ 2 = 1 →
      weighted q t μ V ≤ A * signed μ V)
    (last : ∀ t : Fin k → ℝ, (∀ i, 0 ≤ t i) → ∑ i, t i ^ 2 = 1 →
      weighted q t μ (N K) ≤ A * signed μ (N K))
    (step : ∀ t : Fin k → ℝ, (∀ i, 0 ≤ t i) → ∑ i, t i ^ 2 = 1 →
      ∀ i < K, weighted q t μ (N i) ≤ A * signed μ (N (i+1)) + err i * signed μ V) :
    (∑ i, total r w K N V (μ i) ^ q)^(1/q) ≤ C * signed μ (total r w K N V) := by
  have nn (u : S → ℝ) : 0 ≤ total r w K N V u :=
    add_nonneg (pool_nn hr hr' h u) (mul_nonneg hw (v.nn u))
  apply Lower.weighted_dual_ge_two hq _ (fun i => nn _) (mul_nonneg hC
    (expect_nonneg fun _ _ => nn _))
  intro t ht hs
  change weighted q t μ (total r w K N V) ≤ C * signed μ (total r w K N V)
  rw [weighted_pool,signed_pool]
  exact pool_budget hr hr' hC hA hw (expect_nonneg fun _ _ => v.nn _)
    (expect_nonneg fun _ _ => h.nn _ _) (aux t ht hs) (last t ht hs) (step t ht hs) budget

end SharpMetricCotype.Price
