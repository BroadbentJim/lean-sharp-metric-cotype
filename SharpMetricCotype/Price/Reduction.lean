import SharpMetricCotype.Price.Cotype
import SharpMetricCotype.Price.Obstruction

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Filter Topology Endpoint
variable {q C δ D Γ : ℝ}

/-- A family of finite obstructions can be tested at any desired ratio
of the allowed side to the obstruction side. -/
def allScales (q C δ D : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A →
    ∃ (n b : ℕ) (_ : NeZero b), 0 < n ∧ A * (n:ℝ)^(1/2+δ) ≤ b ∧
      Nonempty (FinitePiece n (4*b) q C (edgeCost q D n b))

theorem lower_feasible (hq : 2 ≤ q) (hD : 0 < D) (h : allScales q C δ D)
    (hΓ : Feasible q C δ Γ) : 1/(4*D) ≤ Γ := by
  obtain ⟨hg,A,hA,hu⟩ := hΓ
  have hf (ε : ℝ) (hε : 0 < ε) : 1 ≤ Γ*D*(4+ε) := by
    obtain ⟨n,b,hb,hn,hl,⟨P⟩⟩ := h (A/ε) (by positivity)
    obtain ⟨m,hm,hm4,hcap,had⟩ := hu n hn
    have ht := force hq hn hD.le P.lengths (dvd_trans (by decide : 2 ∣ 4) hm4)
      hg (had P.X P.cot)
    refine ht.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity))
    rw [div_mul_eq_mul_div,div_le_iff₀ hε] at hl
    rw [div_le_iff₀ (by exact_mod_cast NeZero.pos b : 0 < (b:ℝ))]
    linarith
  have lim : Tendsto (fun ε : ℝ => Γ*D*(4+ε)) (𝓝[>] 0) (𝓝 (Γ*D*(4+0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds))
  have h0 := ge_of_tendsto lim ((eventually_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Set.Ioi 0).mono hf)
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem lower_price (hq : 2 ≤ q) (hD : 0 < D) (h : allScales q C δ D)
    (hu : Feasible q C δ Γ) : 1/(4*D) ≤ price q C δ :=
  le_csInf ⟨Γ,hu⟩ fun _ hΓ => lower_feasible hq hD h hΓ

theorem two_reduction (hC : Real.sqrt 2 < C) (hδ : 0 < δ)
    (h : allScales 2 C δ (11*(Real.sqrt 2/C)^depth δ)) :
    (C/Real.sqrt 2)^depth δ / 44 ≤ price 2 C δ := by
  have hC' : 1 ≤ C := (Real.one_le_sqrt.mpr (by norm_num)).trans hC.le
  have hh := lower_price le_rfl (by positivity) h (feasible_upper le_rfl hC' hδ
    (depth_pos hδ) (depth_ok hδ))
  refine le_trans (le_of_eq ?_) hh
  rw [div_pow,div_pow]
  field_simp
  norm_num

end SharpMetricCotype.Price
