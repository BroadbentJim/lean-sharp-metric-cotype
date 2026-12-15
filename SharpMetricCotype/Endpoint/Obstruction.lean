import SharpMetricCotype.Endpoint.Assembly
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

def side (n : ℕ) := 4 * ⌈Real.sqrt n⌉₊

lemma side_bounds {n : ℕ} (hn : 0 < n) :
    1 ≤ Real.sqrt n ∧ Real.sqrt n ≤ side n ∧ (side n : ℝ) ≤ 8 * Real.sqrt n := by
  have hs : 1 ≤ Real.sqrt n := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  simp only [side, Nat.cast_mul,Nat.cast_ofNat]
  exact ⟨hs,by linarith [Nat.le_ceil (Real.sqrt n)],
    by linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg (n:ℝ))]⟩

lemma side_pos {n : ℕ} (h : 0 < n) : 0 < side n := by
  obtain ⟨h1,h2,_⟩ := side_bounds h
  exact_mod_cast (show (0:ℝ) < side n by linarith)

def edge (q D ε : ℝ) (n : ℕ) := D * (side n : ℝ) ^ (-(1-2/q)) * ε

variable {n M : ℕ} {q D ε Γ : ℝ} {X : Type} [NormedAddCommGroup X]

theorem factor_bound (hn : 0 < n) (hq : 2 ≤ q) (hd : 0 < D) (he : 0 < ε)
    (hg : 0 ≤ Γ) (hM : 0 < M)
    (h : (n:ℝ)^(1/q) ≤ Γ * M * (↑(side n/M+1 : ℕ) * edge q D ε n)) :
    (8*D)⁻¹ * ε⁻¹ ≤ Γ * (1 + (M:ℝ) / Real.sqrt n) := by
  obtain ⟨h1,h2,h3⟩ := side_bounds hn
  have hs : 0 < Real.sqrt n := by linarith
  have hm : 0 < (side n : ℝ) := by linarith
  have hq' : 0 < q := by linarith
  let a := 1 - 2/q
  have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_one hq').mpr hq)
  have hr : (n:ℝ) ^ (1/q) * (Real.sqrt n)^a = Real.sqrt n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      ← Real.rpow_add (by positivity),show 1/q + (1:ℝ)/2*a = 1/2 by unfold a; ring]
  have hu : (M:ℝ) * ↑(side n/M+1 : ℕ) ≤ side n + (M:ℝ) := by
    exact_mod_cast (show M * (side n/M+1) ≤ side n + M by
      rw [Nat.mul_add,mul_one]; exact Nat.add_le_add_right (Nat.mul_div_le _ _) _)
  have hx : Real.sqrt n ≤ Γ * (8*(Real.sqrt n + M)) * D * ε := by
    calc
      _ = _ := hr.symm
      _ ≤ Γ * M * (↑(side n/M+1 : ℕ) * edge q D ε n) * (side n : ℝ)^a :=
        mul_le_mul h (Real.rpow_le_rpow hs.le h2 ha) (by positivity)
          (by unfold edge; positivity)
      _ = Γ * ((M:ℝ) * ↑(side n/M+1 : ℕ)) * D * ε := by
        unfold edge
        rw [Real.rpow_neg hm.le]
        change Γ * M * (↑(side n/M+1 : ℕ) * (D * ((side n : ℝ)^a)⁻¹ * ε)) *
          (side n : ℝ)^a = _
        field_simp
      _ ≤ _ := by
        have hsum : (M:ℝ) * ↑(side n/M+1 : ℕ) ≤ 8 * (Real.sqrt n + M) := by linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum hg) hd.le) he.le
  field_simp
  nlinarith only [hx]

variable [NeZero M]

def ternaryBound (X : Type) [NormedAddCommGroup X] (q Γ : ℝ) (n M : ℕ) [NeZero M] :=
  ∀ g : Torus n M → X, long q g ^ (1/q) ≤
    Γ * M * (𝔼 u : Fin n → Option Bool, cost q g (ternary M u)) ^ (1/q)

theorem obstruction (hn : 0 < n) (hq : 2 ≤ q) (hd : 0 < D) (he : 0 < ε)
    (hg : 0 ≤ Γ) (hM : 2 ∣ M)
    (f : Torus n (side n) → X) (hf : Lengths f (edge q D ε n))
    (hb : Lower.Bound X q Γ n M ∨ ternaryBound X q Γ n M) :
    (8*D)⁻¹ * ε⁻¹ ≤ Γ * (1 + (M:ℝ) / Real.sqrt n) := by
  have h := transfer hf hM (show 2 ∣ side n by unfold side; omega)
  have hs : 0 ≤ ↑(side n/M+1 : ℕ) * edge q D ε n := by unfold edge; positivity
  apply factor_bound hn hq hd he hg (NeZero.pos M)
  rcases hb with hb|hb
  · let law : Cube n → Fin n → Option Bool := fun σ i => some (σ i)
    apply necessary hq hg hs h law
    have hid (σ : Cube n) : ternary M (law σ) = step M σ := by
      funext i
      simp only [ternary,law,step]
      cases σ i <;> rfl
    simp_rw [hid]
    exact hb _
  · exact necessary hq hg hs h id (hb _)

end SharpMetricCotype.Endpoint
