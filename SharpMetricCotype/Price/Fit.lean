import SharpMetricCotype.Price.TwoPiece

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

namespace Two
open Filter
variable {K : ℕ} {r l δ β R B A : ℝ}

theorem count_bound (hl : 0 < l) (hu : l < 1) (hr : 1 ≤ r)
    (hβ : 0 < β) (hK : 0 < K) (hR : 1 ≤ R)
    (h : 8*r*K/((1-l)*β) ≤ B*R) (j : ℕ) :
    (count l β r K j : ℝ) ≤ ((1+B^2)*R^2)^j := by
  have h0 := sub_pos.mpr hu
  induction j with
  | zero => simp [count]
  | succ j ih =>
    have hi := eps_pos hl hu hβ hK j
    have hw : 8*r/eps l β K j ≤ B*R := by
      refine le_trans ?_ h
      unfold eps
      rw [div_div_eq_mul_div,div_le_div_iff_of_pos_right (by positivity),← mul_assoc]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hl.le hu.le)
    let a := (count l β r K j:ℝ)
    have ha : 1 ≤ a := by unfold a; exact_mod_cast count_one hl hu hβ hr hK j
    have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 2)
      (show 0 ≤ a by positivity)
    rw [mul_pow] at ht
    rw [count,pow_succ]
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ a * (8*r/eps l β K j)^2)).le.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ (1+B^2)*R^2))
    change _ ≤ a * ((1+B^2)*R^2)
    linarith only [ht,one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ hR (n:=2))]

theorem eventually_large (h : 2*δ*((K-1:ℕ):ℝ) < 1) (r B : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ((1+B^2)*((n:ℝ)^δ)^2)^(K-1)*r^2 ≤ n := by
  let a := 2*δ*((K-1:ℕ):ℝ)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1-a)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr h)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,ht.eventually
    (eventually_ge_atTop ((1+B^2)^(K-1)*r^2))] with n hn hb
  refine ⟨hn,?_⟩
  have h0 : 0 < (n:ℝ) := by positivity
  rw [Real.rpow_sub h0,Real.rpow_one, le_div_iff₀ (by positivity)] at hb
  have he : (((n:ℝ)^δ)^2)^(K-1) = (n:ℝ)^a := by
    rw [← Real.rpow_mul_natCast h0.le,← Real.rpow_mul_natCast h0.le]
    unfold a
    push_cast
    ring_nf
  rw [mul_pow,he]
  linarith

theorem eventual_fit (hl : 0 < l) (hu : l < 1) (hK : 0 < K) (hδ : 0 < δ)
    (h : 2*δ*((K-1:ℕ):ℝ) < 1) (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∃ b : ℕ, 0 < n ∧ 0 < b ∧ Real.sqrt n ≤ b ∧
      A * (n:ℝ)^(1/2+δ) ≤ b ∧ fit n b K l := by
  let r := (l^K)⁻¹
  have hr : 1 ≤ r := (one_le_inv₀ (by positivity : 0 < l^K)).mpr (pow_le_one₀ hl.le hu.le)
  let B := 8*r*K*r/(1-l)*(A+2)
  filter_upwards [eventually_large h r B] with n hh
  obtain ⟨hn,hb⟩ := hh
  let R := (n:ℝ)^δ
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs := Real.one_le_sqrt.mpr hn'
  have hR : 1 ≤ R := Real.one_le_rpow hn' hδ.le
  let b := ⌈(A+1)*Real.sqrt n*R⌉₊
  have hb0 : 0 < b := by unfold b; positivity
  have hlow : (A+1)*Real.sqrt n*R ≤ b := Nat.le_ceil _
  have hhigh : (b:ℝ) ≤ (A+2)*Real.sqrt n*R := by
    have hh : (b:ℝ) < (A+1)*Real.sqrt n*R + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hh,one_le_mul_of_one_le_of_one_le hs hR]
  refine ⟨b,hn,hb0,?_,?_,?_⟩
  · linarith only [hlow,le_mul_of_one_le_right (by positivity : 0 ≤ Real.sqrt n) hR,
      show 0 ≤ A*Real.sqrt n*R by positivity]
  · rw [Real.rpow_add (by positivity : 0 < (n:ℝ)),← Real.sqrt_eq_rpow]
    change A * (Real.sqrt n*R) ≤ _
    linarith only [hlow,show 0 ≤ Real.sqrt n*R by positivity]
  · have h0 := sub_pos.mpr hu
    have h1 : 8*r*K/((1-l)*(Real.sqrt n / b / r)) ≤ B*R := by
      unfold B
      field_simp; nlinarith
    exact le_trans (mul_le_mul_of_nonneg_right
      (count_bound hl hu hr (by positivity) hK hR h1 (K-1)) (sq_nonneg r)) hb

theorem exists_fit (hl : 0 < l) (hu : l < 1) (hK : 0 < K) (hδ : 0 < δ)
    (h : 2*δ*((K-1:ℕ):ℝ) < 1) (hA : 0 < A) :
    ∃ n b : ℕ, 0 < n ∧ 0 < b ∧ Real.sqrt n ≤ b ∧
      A * (n:ℝ)^(1/2+δ) ≤ b ∧ fit n b K l := by
  exact (eventual_fit hl hu hK hδ h hA).exists

end Two

end SharpMetricCotype.Price
