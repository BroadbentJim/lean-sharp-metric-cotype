import SharpMetricCotype.Price.Fit

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

variable {C δ : ℝ}

theorem depth_strict (hδ : 0 < δ) :
    2*δ*((depth δ-1:ℕ):ℝ) < 1 := by
  have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/(2*δ))
  rw [Nat.cast_sub (depth_pos hδ),Nat.cast_one,mul_comm,← lt_div_iff₀ (by positivity)]
  unfold depth
  linarith

theorem scales_two {K : ℕ} (hC : Real.sqrt 2 < C) (hK : 0 < K)
    (hδ : 0 < δ) (h : 2*δ*((K-1:ℕ):ℝ) < 1) :
    allScales 2 C δ (11*(Real.sqrt 2/C)^K) := by
  have hc : 0 < C := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).trans hC
  intro A hA
  obtain ⟨n,b,hn,hb,hs,ha,hf⟩ := Two.exists_fit (by positivity) ((div_lt_one hc).mpr hC)
    hK hδ h hA
  let _ : NeZero b := ⟨hb.ne'⟩
  exact ⟨n,b,inferInstance,hn,ha,two_piece hC hK hn hs hf⟩

/-- The two-sided bound with the same ceiling in both exponents. -/
theorem price_two (hC : Real.sqrt 2 < C) (hδ : 0 < δ) :
    (C/Real.sqrt 2)^depth δ / 44 ≤ price 2 C δ ∧
    price 2 C δ ≤ 2*Real.exp 3*C^depth δ :=
  ⟨two_reduction hC hδ (scales_two hC (depth_pos hδ) hδ (depth_strict hδ)),
    price_two_upper ((Real.one_le_sqrt.mpr (by norm_num)).trans hC.le) hδ⟩

end SharpMetricCotype.Price
