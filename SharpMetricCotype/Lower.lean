module

public import SharpMetricCotype.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! The numerical obstruction in Theorem 2. Here m is even and need
not be a multiple of four. The constant Γ is on the norm, not the moment. -/
noncomputable section
namespace SharpMetricCotype.Lower
open Finset Enflo
open scoped BigOperators
variable {X : Type*} [NormedAddCommGroup X] {n m : ℕ} [NeZero m] {q Γ : ℝ}

def Bound (X : Type*) [NormedAddCommGroup X] (q Γ : ℝ) (n m : ℕ) [NeZero m] :=
  ∀ f : Torus n m → X, long q f ^ (1/q) ≤ Γ * m * short q f ^ (1/q)

theorem obstruction {N M : ℝ} (hq : 2 ≤ q) (hΓ : 0 < Γ)
    (hN : 0 ≤ N) (hM : 0 < M)
    (h : N ^ (1/q) * (M/2) ^ (1-2/q) ≤ Γ*M) :
    (2:ℝ) ^ (1-q/2) * Γ ^ (-q/2) * Real.sqrt N ≤ M := by
  have hq' : 0 < q := by linarith
  have ha := Real.rpow_le_rpow (by positivity) h (by positivity : 0 ≤ q/2)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hN,
    ← Real.rpow_mul (by positivity), show 1/q * (q/2) = 1/2 by field_simp,
    show (1-2/q)*(q/2) = q/2-1 by field_simp,
    Real.div_rpow hM.le (by norm_num), Real.rpow_sub hM, Real.rpow_one,
    Real.mul_rpow hΓ.le hM.le] at ha
  rw [show 1-q/2 = -(q/2-1) by ring, Real.rpow_neg (by norm_num),
    neg_div, Real.rpow_neg hΓ.le, Real.sqrt_eq_rpow]
  have hh := (div_le_iff₀ (by positivity : 0 < (2:ℝ) ^ (q/2-1))).mp
    (show N ^ ((1:ℝ)/2) * (M ^ (q/2) / M) / (2:ℝ) ^ (q/2-1) ≤
      Γ ^ (q/2) * M ^ (q/2) by rwa [mul_div_assoc])
  have h1 := (div_le_iff₀ hM).mp (by rwa [mul_div_assoc] :
    N ^ ((1:ℝ)/2) * M ^ (q/2) / M ≤ Γ ^ (q/2) * M ^ (q/2) * (2:ℝ) ^ (q/2-1))
  field_simp
  rw [show (q-2)/2 = q/2-1 by ring]
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < M ^ (q/2))).mp
  linarith only [h1]

theorem of_map (hq : 2 ≤ q) (hΓ : 0 < Γ) (hb : Bound X q Γ n m)
    (f : Torus n m → X)
    (hs : ∀ ε : Cube n, ∀ x, ‖f (x + step m ε) - f x‖ ≤ 1)
    (hl : ∀ j : Fin n, ∀ x, ((m:ℝ)/2) ^ (1-2/q) ≤ ‖f (x + axis m j) - f x‖) :
    (2:ℝ) ^ (1-q/2) * Γ ^ (-q/2) * Real.sqrt n ≤ m := by
  have hq' : 0 < q := by linarith
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  have he : short q f ≤ 1 := by
    apply expect_le univ_nonempty
    intro ε _
    apply expect_le univ_nonempty
    intro x _
    exact Real.rpow_le_one (norm_nonneg _) (hs ε x) hq'.le
  let r := ((m:ℝ)/2) ^ (1-2/q)
  have hr : 0 ≤ r := by unfold r; positivity
  have ht : (n:ℝ)*r^q ≤ long q f := by
    have heq : (n:ℝ)*r^q = ∑ _ : Fin n, r^q := by simp
    rw [heq]
    apply sum_le_sum
    intro j _
    apply le_expect univ_nonempty
    intro x _
    exact Real.rpow_le_rpow hr (hl j x) hq'.le
  apply obstruction hq hΓ (by positivity) hm
  have ha := Real.rpow_le_rpow (by positivity) ht (by positivity : 0 ≤ 1/q)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hr,
    mul_one_div_cancel hq'.ne', Real.rpow_one] at ha
  exact ha.trans ((hb f).trans (mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one (short_nonneg q f) he (by positivity))))

section Scalar

/-- All nonzero translates of the indicator have the same cost. -/
def atom (x : Torus n m) : ℝ := if x = 0 then 1 else 0

theorem atom_cost {v : Torus n m} (hv : v ≠ 0) :
    cost 2 atom v = 2 / (Fintype.card (Torus n m) : ℝ) := by
  have he (x : Torus n m) : ‖atom (x+v) - atom x‖ ^ (2:ℝ) =
      (if x = -v then (1:ℝ) else 0) + (if x = 0 then 1 else 0) := by
    by_cases h : x = 0
    · subst x
      simp [atom, hv]
    by_cases h' : x = -v
    · subst x
      simp [atom, hv]
    simp [atom, h, h', show x + v ≠ 0 from mt eq_neg_of_add_eq_zero_left h']
  simp only [cost, he, expect_eq_sum_div_card, sum_add_distrib]
  simp
  norm_num

theorem scalar (hn : 0 < n) (hm : 2 ∣ m) (hΓ : 0 < Γ) (hb : Bound ℝ 2 Γ n m) :
    Γ⁻¹ * Real.sqrt n ≤ m := by
  have hm0 := NeZero.pos m
  have : Fact (1 < m) := ⟨by omega⟩
  let a := 2 / (Fintype.card (Torus n m) : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hs : short 2 (atom (n := n) (m := m)) = a := by
    unfold short
    rw [← expect_const (univ_nonempty : (univ : Finset (Cube n)).Nonempty) a]
    apply expect_congr rfl
    intro ε _
    apply atom_cost
    intro h
    have hi := congrFun h (⟨0,hn⟩ : Fin n)
    simp only [step, Pi.zero_apply] at hi
    split at hi <;> simp at hi
  have hl : long 2 (atom (n := n) (m := m)) = n * a := by
    have hx (j : Fin n) : axis m j ≠ (0 : Torus n m) := by
      intro h
      have h0 := congrFun h j
      simp only [axis, Pi.single_eq_same, Pi.zero_apply, ZMod.natCast_eq_zero_iff] at h0
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h0
    simp [long, fun j => atom_cost (hx j), a]
  have hb' := hb atom
  rw [hs, hl, Real.mul_rpow (by positivity) ha.le] at hb'
  rw [inv_mul_le_iff₀ hΓ, Real.sqrt_eq_rpow]
  exact (mul_le_mul_iff_left₀ (by positivity : 0 < a ^ ((1:ℝ)/2))).mp hb'

theorem sign_pair (i j : Fin n) :
    (𝔼 ε : Cube n, sign (ε i) * sign (ε j)) = if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl, ← expect_const (univ_nonempty : (univ : Finset (Cube n)).Nonempty) (1:ℝ)]
    apply expect_congr rfl
    intro ε _
    cases ε i <;> norm_num [sign]
  rw [ite_eq_right h]
  let toggle : Bool ≃ Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩
  let flip : Cube n ≃ Cube n := Equiv.piCongrRight
    (fun k => if k = i then toggle else Equiv.refl Bool)
  have hi (ε : Cube n) : sign (flip ε i) = -sign (ε i) := by
    have he : flip ε i = !ε i := by simp [flip,toggle]
    rw [he]
    cases ε i <;> simp [sign]
  have hj (ε : Cube n) : flip ε j = ε j := by simp [flip,h]
  have he := Fintype.expect_equiv flip (fun ε => sign (ε i) * sign (ε j))
    (fun ε => -(sign (ε i) * sign (ε j))) (fun ε => by simp [hi,hj])
  rw [expect_neg_distrib] at he
  linarith

theorem real_cotype : HasCotype ℝ 2 1 := by
  intro n v
  have hr (ε : Cube n) : rademacherSum v ε = ∑ i, sign (ε i) * v i := by
    unfold rademacherSum
    apply sum_congr rfl
    intro i _
    cases ε i <;> simp [sign]
  have he : (𝔼 ε : Cube n, (rademacherSum v ε)^2) = ∑ i, (v i)^2 := by
    simp only [hr, sq, sum_mul, mul_sum, expect_sum_comm]
    apply sum_congr rfl
    intro i _
    have hs (j : Fin n) : (𝔼 ε : Cube n, sign (ε j) * v j * (sign (ε i) * v i)) =
        (if j = i then 1 else 0) * (v i * v j) := by
      rw [← sign_pair, expect_mul]
      apply expect_congr rfl
      intro ε _
      ring
    simp [hs,ite_mul]
  rw [expect_eq_sum_div_card, card_univ] at he
  simp only [Cube, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] at he
  simp only [familyLp, cubeLp, Real.norm_eq_abs, Real.rpow_two, sq_abs, one_mul, he, le_refl]

end Scalar
end SharpMetricCotype.Lower
