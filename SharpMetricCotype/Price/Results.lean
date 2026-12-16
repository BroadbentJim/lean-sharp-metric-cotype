import SharpMetricCotype.Price.Upper

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

variable {n p m M : ℕ} {q C δ Γ : ℝ}

theorem norm_iff {X : Type*} [NormedAddCommGroup X] [NeZero m] (hq : 0 < q)
    (hΓ : 0 ≤ Γ) :
    Admissible X q n m (Γ^q) ↔
      ∀ f : Torus n m → X, long q f ^ (1/q) ≤ Γ * m * short q f ^ (1/q) := by
  refine ⟨fun h f => ?_, of_root hq hΓ⟩
  have ht := h.norm hq (by positivity) f
  rwa [← Real.rpow_mul hΓ,mul_one_div_cancel hq.ne',Real.rpow_one] at ht

theorem upper_transfer [NeZero m] [NeZero M] (hq : 1 ≤ q) (hm : 4 ∣ m) (hM : 4 ∣ M)
    (hΓ : 0 ≤ Γ) (h : common q C Γ n m) :
    common q C (Γ*(1+2*m/(M:ℝ))) n M := by
  intro X _ _ _ hx
  exact transfer hq hm hM hΓ (h X hx)

theorem upper_all [NeZero M] (hq : 2 ≤ q) (hC : 1 ≤ C) (hδ : 0 < δ) (hn : 0 < n)
    (hp : 0 < p) (hs : 1 ≤ 2*δ*growth q p)
    (hM : 4 ∣ M) (hbig : 40*((p:ℝ)+1)^(2*p)*(n:ℝ)^(1/2+δ) ≤ M) :
    common q C (6*Real.exp 3*C^p) n M := by
  obtain ⟨m,hm,hm4,hb,hu⟩ := upper_side hq hC hδ hn hp hs
  have h := upper_transfer (by linarith : 1 ≤ q) hm4 hM (by positivity) hu
  have hM' : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  intro X _ _ _ hx
  refine weaken (by linarith : 0 < q) (by positivity) (h X hx) ?_
  have hr : 1+2*m/(M:ℝ) ≤ 3 := by
    rw [← le_sub_iff_add_le', div_le_iff₀ hM']
    linarith
  exact (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2*Real.exp 3*C^p)).trans_eq (by ring)

theorem feasible_upper (hq : 2 ≤ q) (hC : 1 ≤ C) (hδ : 0 < δ)
    (hp : 0 < p) (hs : 1 ≤ 2*δ*growth q p) :
    Feasible q C δ (2*Real.exp 3*C^p) :=
  ⟨by positivity,40*((p:ℝ)+1)^(2*p),by positivity,fun n hn => upper_side hq hC hδ hn hp hs⟩

theorem price_le (h : Feasible q C δ Γ) : price q C δ ≤ Γ :=
  csInf_le (s:={x | Feasible q C δ x}) ⟨0,fun _ hx => hx.1⟩ h

def depth (δ : ℝ) := ⌈1/(2*δ)⌉₊

theorem depth_pos (hδ : 0 < δ) : 0 < depth δ := by unfold depth; positivity

theorem depth_ok (hδ : 0 < δ) : 1 ≤ 2*δ*growth 2 (depth δ) := by
  have h : growth 2 (depth δ) = depth δ := by simp [growth]
  rw [h,mul_comm,← div_le_iff₀ (by positivity)]
  exact Nat.le_ceil _

theorem price_two_upper (hC : 1 ≤ C) (hδ : 0 < δ) :
    price 2 C δ ≤ 2*Real.exp 3*C^(depth δ) :=
  price_le (feasible_upper le_rfl hC hδ (depth_pos hδ) (depth_ok hδ))

theorem two_all [NeZero M] (hC : 1 ≤ C) (hδ : 0 < δ) (hn : 0 < n)
    (hM : 4 ∣ M)
    (hbig : 40*((depth δ:ℝ)+1)^(2*depth δ)*(n:ℝ)^(1/2+δ) ≤ M) :
    common 2 C (6*Real.exp 3*C^(depth δ)) n M :=
  upper_all le_rfl hC hδ hn (depth_pos hδ) (depth_ok hδ) hM hbig

end SharpMetricCotype.Price
