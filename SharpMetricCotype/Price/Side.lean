import SharpMetricCotype.Price.Bill
import SharpMetricCotype.Price.Fixed

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Real Moving
variable {C : ℝ} {n M K p : ℕ} [NeZero M]

def sidePrice (C : ℝ) (n M : ℕ) [NeZero M] :=
  sInf {Γ | 0 ≤ Γ ∧ common 2 C Γ n M}

lemma moving_lower (hC : sqrt 2 < C) (hn : 0 < n) (hM : 4 ∣ M) (hh : sqrt n ≤ M)
    (hk : 0 < K) (h : bill (sqrt 2/C) (log (M/sqrt n)) K ≤ log n)
    {Γ : ℝ} (hΓ : 0 ≤ Γ) (hc : common 2 C Γ n M) :
    (C/sqrt 2)^K / 55 ≤ Γ := by
  have hp : 0 < C := (sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).trans hC
  have hf := fit_of_bill (by positivity) ((div_lt_one hp).mpr hC) hk hn hh h
  obtain ⟨P⟩ := two_piece hC hk hn hh hf
  have hu := force le_rfl hn (by positivity) P.lengths (dvd_trans (by decide : 2 ∣ 4) hM)
    hΓ (hc P.X P.cot)
  have hM' : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  rw [div_self hM'.ne',div_pow] at hu
  rw [div_pow]
  field_simp at hu ⊢
  linarith

theorem moving_side (hC : sqrt 2 < C) (hn : 0 < n) (hM : 4 ∣ M) (hh : sqrt n ≤ M)
    (hk : 0 < K) (h : bill (sqrt 2/C) (log (M/sqrt n)) K ≤ log n)
    (hp : log n ≤ 2*p*log (M/sqrt n) + (p:ℝ)*(p-1)*log (Moving.base C)) :
    (C/sqrt 2)^K / 55 ≤ sidePrice C n M ∧
      sidePrice C n M ≤ 81*(p+1:ℝ)*Moving.base C^p := by
  have h1 : 1 ≤ C := (one_le_sqrt.mpr (by norm_num)).trans hC.le
  have hB := base_ge h1
  have hu := Moving.upper h1 hn hM hh hp
  have hx : 0 ≤ 81*(p+1:ℝ)*Moving.base C^p := by positivity
  unfold sidePrice
  exact ⟨le_csInf ⟨_,hx,hu⟩ fun _ hg => moving_lower hC hn hM hh hk h hg.1 hg.2,
    csInf_le ⟨0,fun _ hg => hg.1⟩ ⟨hx,hu⟩⟩

def steps (C L u : ℝ) := 1+⌈(sqrt (u^2+L*log (Moving.base C))-u)/log (Moving.base C)⌉₊

lemma steps_ok (hC : 1 ≤ C) {L u : ℝ} (hL : 0 ≤ L) (hu : 0 ≤ u) :
    let p := (steps C L u:ℝ)
    L ≤ 2*p*u + p*(p-1)*log (Moving.base C) := by
  let a := log (Moving.base C)
  have ha : 0 < a := Real.log_pos (by linarith [base_ge hC])
  let k := ⌈(sqrt (u^2+L*a)-u)/a⌉₊
  have hk : sqrt (u^2+L*a) - u ≤ (k:ℝ)*a := (div_le_iff₀ ha).mp (Nat.le_ceil _)
  have he := pow_le_pow_left₀ (Real.sqrt_nonneg _) (sub_le_iff_le_add.mp hk) 2
  rw [sq_sqrt (by positivity)] at he
  change L ≤ 2*(↑(1+k):ℝ)*u + (↑(1+k):ℝ)*(↑(1+k:ℕ)-1)*a
  push_cast
  apply le_of_mul_le_mul_right _ ha
  linarith only [he,mul_nonneg hu ha.le,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sq_nonneg a)]

end SharpMetricCotype.Price
