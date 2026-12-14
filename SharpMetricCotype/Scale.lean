module

public import SharpMetricCotype.Basic
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-! A polynomial choice of stride. For p rounds take H=t^p, k=H², s=tH.
The extra t in each stride pays for the ratio between adjacent widths. -/
noncomputable section
namespace SharpMetricCotype

def width (p t : ℕ) := t^p
def blocks (p t : ℕ) := (width p t)^2
def jump (p t : ℕ) := width p t * t
def side (p t j : ℕ) := 4 * width p t * (jump p t)^j

theorem even_jump {t : ℕ} (p : ℕ) (he : 2 ∣ t) : 2 ∣ jump p t :=
  dvd_mul_of_dvd_right he _

theorem side_succ (p t j : ℕ) : side p t (j+1) = side p t j * jump p t := by
  simp only [side, pow_succ, mul_assoc]

theorem side_four (p t j : ℕ) : 4 ∣ side p t j :=
  dvd_mul_of_dvd_left (dvd_mul_right 4 _) _

theorem side_pos {t : ℕ} (ht : 0 < t) (p j : ℕ) : 0 < side p t j := by
  unfold side jump width
  positivity

theorem dimension_pow (p t : ℕ) : blocks p t ^ p = t^(2*p*p) := by
  simp only [blocks, width, ← pow_mul, Nat.mul_comm p 2]

theorem side_pow (p t : ℕ) : side p t p = 4 * t^(p*p+2*p) := by
  unfold side jump width
  rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add, ← pow_add]
  congr 2
  ring

/-- At every stage, the old side length dominates the square root of the new dimension. -/
theorem dimension_le_sq (p t j : ℕ) (ht : 1 ≤ t) :
    blocks p t * blocks p t ^ j ≤ side p t j ^ 2 := by
  have h : width p t * width p t ^ j ≤ side p t j := by
    unfold side jump
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ ht) _)
  apply le_trans _ (Nat.pow_le_pow_left h 2)
  rw [mul_pow, ← pow_mul, Nat.mul_comm j 2, pow_mul]
  exact le_rfl

/-- Explicit padding. Both the number of rounds and the prefactor are
independent of the requested dimension n. -/
theorem choose_scale {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : ℕ, 0 < p ∧ ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 0 < n →
      ∃ t : ℕ, 2 ≤ t ∧ 2 ∣ t ∧ n ≤ blocks p t ^ p ∧
        (side p t p : ℝ) ≤ A * (n:ℝ)^(1/2+δ) := by
  obtain ⟨p,hp⟩ := exists_nat_gt (1/δ)
  have hp0 : (0:ℝ) < p := lt_trans (by positivity) hp
  have hpN : 0 < p := by exact_mod_cast hp0
  have hmul : (1:ℝ) ≤ p*δ := ((div_lt_iff₀ hδ).mp hp).le
  let a := 2*p*p
  let b := p*p+2*p
  have ha : (0:ℝ) < a := by unfold a; positivity
  have hex : (1 / (a:ℝ)) * b ≤ 1/2 + δ := by
    rw [one_div, inv_mul_le_iff₀ ha]
    unfold a b
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hmul hp0.le]
  refine ⟨p, hpN, 4 * (4:ℝ)^b, by positivity, ?_⟩
  intro n hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  let x := (n:ℝ)^(1/(a:ℝ))
  have hx : 1 ≤ x := Real.one_le_rpow hn1 (by positivity)
  have hx0 : 0 ≤ x := by linarith
  let t := 2 * ⌈x⌉₊
  have hceil : (1 : ℝ) ≤ ↑⌈x⌉₊ := hx.trans (Nat.le_ceil x)
  have hc : 1 ≤ ⌈x⌉₊ := by exact_mod_cast hceil
  have hl : x ≤ (t:ℝ) := (Nat.le_ceil x).trans (by unfold t; push_cast; linarith)
  have hu : (t:ℝ) ≤ 4 * x := by
    unfold t
    push_cast
    linarith [Nat.ceil_lt_add_one hx0]
  refine ⟨t, by unfold t; omega, dvd_mul_right 2 _, ?_, ?_⟩
  · rw [dimension_pow]
    have hpow : x^a = (n:ℝ) := by
      unfold x
      rw [← Real.rpow_mul_natCast (by positivity), one_div_mul_cancel ha.ne', Real.rpow_one]
    have hh : (n:ℝ) ≤ (t:ℝ)^a := hpow ▸ pow_le_pow_left₀ hx0 hl a
    change n ≤ t^a
    exact_mod_cast hh
  · rw [side_pow]
    push_cast
    calc
      _ ≤ (4:ℝ) * (4 * x)^b := by gcongr
      _ = (4:ℝ) * 4^b * (n:ℝ)^(1/(a:ℝ) * b) := by
        rw [mul_pow, Real.rpow_mul_natCast (by positivity)]
        unfold x
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hex)
        (by positivity)

end SharpMetricCotype
