import SharpMetricCotype.Price.Iteration
import SharpMetricCotype.Price.Transfer

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

variable {n T t p : ℕ} {q C δ Γ D : ℝ}

def side (q C Γ A : ℝ) (n : ℕ) : Prop :=
  ∃ (m : ℕ) (_ : NeZero m), 4 ∣ m ∧ (m:ℝ) ≤ A ∧ common q C Γ n m

theorem upper_schedule (hq : 2 ≤ q) (hC : 1 ≤ C) (hδ : 0 < δ) (hn : 0 < n)
    (ht : 0 < t) (hT : 0 < T) (hD : 1+1/(T:ℝ) ≤ D) (hr : rate C t T ≤ D)
    (hp : 1 ≤ 2*δ*growth q p) (hΓ : 2*D^p ≤ Γ) :
    side q C Γ (40*(T:ℝ)^p*(n:ℝ)^(1/2+δ)) n := by
  have hq' : 0 < q := by linarith
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 1 ≤ D := (le_add_of_nonneg_right (by positivity)).trans hD
  have ht' : (1:ℝ) ≤ T := by exact_mod_cast hT
  let R := (n:ℝ)^δ
  let N := Real.sqrt n
  have hR : 1 ≤ R := Real.one_le_rpow hn' hδ.le
  have hN : 1 ≤ N := Real.one_le_sqrt.mpr hn'
  have ha : N ≤ R ^ growth q p := by
    unfold N R
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
  obtain ⟨j,h,m,hm,G,hj,hh,hm4,he,hb,hg,hG,hres,hcom⟩ :=
    iterate hq hC hR hN ht hT hD hr p
  rw [min_eq_left ha] at hg
  have hg' : n ≤ h^2 := by
    have hw := (Real.sqrt_le_iff).mp hg
    exact_mod_cast hw.2
  refine ⟨m,hm,hm4,?_,?_⟩

  · have hceil : (⌈R⌉₊:ℝ) ≤ 2*R := by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ R)]
    rw [he,Real.rpow_add (by positivity : 0 < (n:ℝ)),← Real.sqrt_eq_rpow]
    push_cast
    refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hceil (by norm_num : (0:ℝ) ≤ 4))
      (pow_le_pow_right₀ ht' hj) (by positivity) (by positivity)) hb
        (by positivity) (by positivity)).trans_eq ?_
    unfold N R
    ring
  · intro X _ _ _ hx
    have hG' : G ≤ 2*D^j := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (T:ℝ)^j)
      linarith
    exact weaken hq' hG ((hcom X hx).pad hq' hg')
      (hG'.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd hj)
        (by norm_num : (0:ℝ) ≤ 2)).trans hΓ))

theorem upper_fast (hq : 2 ≤ q) (hC : 1 ≤ C) (hδ : 0 < δ) (hn : 0 < n)
    (hp : 1 ≤ 2*δ*growth q p) :
    side q C (2*((2 + 2*Real.sqrt 2)*C)^p) (40*(n:ℝ)^(1/2+δ)) n := by
  have hd : 1 + 1/(↑(1:ℕ):ℝ) ≤ (2 + 2*Real.sqrt 2)*C := by
    push_cast
    nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have hr : rate C 1 1 ≤ (2 + 2*Real.sqrt 2)*C := by
    unfold rate
    norm_num
    exact le_of_eq (mul_comm _ _)
  simpa using upper_schedule hq hC hδ hn one_pos one_pos hd hr hp le_rfl

theorem rate_le (hC : 1 ≤ C) (hp : 0 < p) :
    rate C p ((p+1)^2) ≤ C*(1+3/p) := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ C)
  push_cast
  have hs : Real.sqrt ((p:ℝ)+1) ≤ (p:ℝ)+1 := by
    rw [Real.sqrt_le_iff]
    constructor <;> nlinarith
  have ht : 2 * Real.sqrt ((p:ℝ)+1)/((p:ℝ)+1)^2 ≤ 2/(p:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg p)]
  rw [add_div, div_self (by positivity : (p:ℝ) ≠ 0)]
  simp only [div_eq_mul_inv] at ht ⊢
  linarith

theorem upper_side (hq : 2 ≤ q) (hC : 1 ≤ C) (hδ : 0 < δ) (hn : 0 < n)
    (hp : 0 < p) (hs : 1 ≤ 2*δ*growth q p) :
    side q C (2*Real.exp 3*C^p) (40*((p:ℝ)+1)^(2*p)*(n:ℝ)^(1/2+δ)) n := by
  have hd : 1+1/(↑((p+1)^2 : ℕ):ℝ) ≤ C*(1+3/p) := by
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hC)
    push_cast
    apply add_le_add_right
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hg : 2*(C*(1+3/p))^p ≤ 2*Real.exp 3*C^p := by
    have he := Real.add_one_le_exp (3/p)
    rw [add_comm] at he
    have hh := pow_le_pow_left₀ (by positivity) he p
    rw [← Real.exp_nat_mul, show (p:ℝ)*(3/p) = 3 by field_simp] at hh
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ C^p)]
  have hu := upper_schedule hq hC hδ hn hp (by positivity) hd (rate_le hC hp) hs hg
  simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_one,← pow_mul] using hu

end SharpMetricCotype.Price
