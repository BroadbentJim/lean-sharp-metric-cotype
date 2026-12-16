import SharpMetricCotype.Price.Recurrence
import SharpMetricCotype.Padding

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

variable {q C R N D Γ : ℝ} {p t T h j m : ℕ}

theorem half_base {X : Type*} [NormedAddCommGroup X] [NeZero m] (hq : 1 ≤ q) (hm : 2 ∣ m) : Admissible X q 1 m ((1/2:ℝ)^q) := by
  intro f
  have he : m / 2 + m / 2 = m := by omega
  have ha : -((m / 2 : ℕ) : ZMod m) = ((m / 2 : ℕ) : ZMod m) := by
    apply neg_eq_iff_add_eq_zero.mpr
    rw [← Nat.cast_add, he, ZMod.natCast_self]
  have hh (ε : Cube 1) : (m / 2) • step m ε = axis m (0 : Fin 1) := by
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    cases h : ε 0 <;> simp [step, axis, h, nsmul_eq_mul, ha]
  have hm0 := NeZero.pos m
  have ht (ε : Cube 1) : long q f ≤ (1/2:ℝ)^q * (m:ℝ)^q * cost q f (step m ε) := by
    simp only [long, Fin.sum_univ_one]
    have h := path_cost hq f (step m ε) (m / 2) (by omega)
    have ha' : (↑(m/2):ℝ) + (↑(m/2):ℝ) = m := by exact_mod_cast he
    rw [hh, show (↑(m/2):ℝ) = 1/2 * m by linarith,Real.mul_rpow (by norm_num) (by positivity)] at h
    exact h
  rw [short, mul_expect, ← Fintype.expect_const (ι := Cube 1) (long q f)]
  exact expect_le_expect fun ε _ => ht ε

def growth (q : ℝ) (j : ℕ) := ∑ i ∈ range j, (q/2)^(i+1)

lemma growth_succ (q : ℝ) (j : ℕ) :
    growth q (j+1) = (1+growth q j) * (q/2) := by
  unfold growth
  rw [sum_range_succ',add_mul,sum_mul]
  simp only [pow_succ,pow_zero,one_mul]
  ring

theorem choose_raw (hR : 1 ≤ R) (hh : 0 < h) (hn : (h:ℝ) < N) (hq : 2 ≤ q) :
    ∃ H : ℕ, 0 < H ∧ 4 ∣ H ∧
      (↑(H*h):ℝ) ≤ 5*N ∧
      min N ((R*h)^(q/2)) ≤ (↑(H*h):ℝ) ∧
      (↑(H^2*h^2):ℝ)^(1/q) ≤ 5*R*h := by
  have hq' : 0 < q := by linarith
  have hr : 0 < R := by linarith
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hw : 1 ≤ q/2 := by linarith
  let A := (R*h)^(q/2)
  have ha : (h:ℝ) ≤ A :=
    (le_mul_of_one_le_left (by positivity) hR).trans
      (Real.self_le_rpow_of_one_le (one_le_mul_of_one_le_of_one_le hR hh') hw)
  let B := min N A
  have hb : 0 < B := lt_min (lt_trans (by positivity) hn) (lt_of_lt_of_le (by positivity) ha)
  let H := 4 * ⌈B/(4*h)⌉₊
  have hH : 0 < H := by unfold H; positivity
  have h1 : B ≤ (↑(H*h):ℝ) := by
    have h0 := (div_le_iff₀ (by positivity : 0 < 4*(h:ℝ))).mp (Nat.le_ceil (B/(4*h)))
    unfold H
    push_cast
    linarith
  have h2 : (↑(H*h):ℝ) ≤ 5*B := by
    have h0 := Nat.ceil_lt_add_one (by positivity : 0 ≤ B/(4*h))
    rw [← sub_lt_iff_lt_add] at h0
    have h3 : (h:ℝ) ≤ B := le_min hn.le ha
    have h4 := (lt_div_iff₀ (by positivity : 0 < 4*(h:ℝ))).mp h0
    unfold H
    push_cast
    linarith
  refine ⟨H,hH,dvd_mul_right _ _,h2.trans (by have : B ≤ N := min_le_left _ _; linarith),
    h1,?_⟩
  · have h3 := h2.trans (mul_le_mul_of_nonneg_left (min_le_right N A) (by norm_num : (0:ℝ) ≤ 5))
    rw [← mul_pow,Nat.cast_pow,← Real.rpow_natCast_mul (by positivity)]
    rw [Nat.cast_ofNat]
    refine (Real.rpow_le_rpow (by positivity) h3 (by positivity : 0 ≤ 2*(1/q))).trans ?_
    unfold A
    rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul (by positivity),
      show q/2*(2*(1/q)) = 1 by field_simp,Real.rpow_one, mul_assoc (5:ℝ) R]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num)
      (by rw [← mul_div_assoc]; exact (div_le_iff₀ hq').mpr (by linarith))) (by positivity)

theorem choose_step (hR : 1 ≤ R) (hh : 0 < h) (hn : (h:ℝ) < N) (hq : 2 ≤ q)
    (hg : R ^ growth q j ≤ h) :
    ∃ H : ℕ, 0 < H ∧ 4 ∣ H ∧
      (↑(H*h):ℝ) ≤ 5*N ∧
      min N (R ^ growth q (j+1)) ≤ (↑(H*h):ℝ) ∧
      (↑(H^2*h^2):ℝ)^(1/q) ≤ 5*R*h := by
  obtain ⟨H,hH,h4,h1,h2,h3⟩ := choose_raw hR hh hn hq
  refine ⟨H,hH,h4,h1,le_trans (min_le_min le_rfl ?_) h2,h3⟩
  have hr : 0 < R := by linarith
  rw [growth_succ,Real.rpow_mul hr.le,Real.rpow_add hr,Real.rpow_one]
  exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hg hr.le) (by positivity)

end SharpMetricCotype.Price
