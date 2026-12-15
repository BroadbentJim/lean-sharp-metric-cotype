import SharpMetricCotype.Lower

/-! All-side transfer for pointwise estimates, including the seam and stationary steps. -/
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

variable {n m M : ℕ} {X : Type*} [NormedAddCommGroup X]

def inc (m : ℕ) : Option Bool → ZMod m
  | none => 0
  | some true => 1
  | some false => -1

def ternary (m : ℕ) (u : Fin n → Option Bool) : Torus n m := fun i => inc m (u i)

structure Lengths (f : Torus n m → X) (s : ℝ) : Prop where
  far : ∀ x j, 1 ≤ ‖f (x + axis m j) - f x‖
  near : ∀ x u, ‖f (x + ternary m u) - f x‖ ≤ s

variable [NeZero M]
def rescale (m : ℕ) (x : ZMod M) : ZMod m := ↑(x.val*m/M)

lemma rescale_nat (a : ℕ) : rescale m (a : ZMod M) = ↑(a*m/M) := by
  have hp := NeZero.pos M
  rw [rescale, ZMod.val_natCast]
  have h : (a%M)*m/M + (a/M)*m = a*m/M := by
    conv_rhs => lhs; lhs; rw [← Nat.mod_add_div a M]
    rw [add_mul, mul_assoc, Nat.add_mul_div_left _ _ hp]
  conv_rhs => rw [← h, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]

lemma rescale_half (hM : 2 ∣ M) (hm : 2 ∣ m) (x : ZMod M) :
    rescale m (x + ((M/2 : ℕ) : ZMod M)) = rescale m x + ↑(m/2 : ℕ) := by
  have hh : (M/2)*m = M*(m/2) := by
    conv_rhs => lhs; rw [show M = (M/2)*2 by omega]
    rw [mul_assoc,show 2*(m/2) = m by omega]
  have hg := rescale_nat (M := M) (m := m) (x.val + M/2)
  rw [Nat.cast_add, ZMod.natCast_zmod_val] at hg
  rw [hg, rescale, add_mul, hh, Nat.add_mul_div_left _ _ (NeZero.pos M), Nat.cast_add]

lemma rescale_one (x : ZMod M) :
    ∃ a : ℕ, a ≤ m/M+1 ∧ rescale m (x+1) = rescale m x + a := by
  have hp := NeZero.pos M
  have hl : x.val*m/M ≤ (x.val+1)*m/M :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
  refine ⟨(x.val+1)*m/M - x.val*m/M, ?_, ?_⟩
  · have ha := Nat.div_add_mod (x.val*m) M
    have ht := Nat.mod_lt (x.val*m) hp
    have hc := Nat.div_add_mod m M
    have hd := Nat.mod_lt m hp
    rw [Nat.sub_le_iff_le_add, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hp,
      mul_comm _ M, Nat.mul_succ, Nat.mul_add, Nat.mul_succ, add_mul, one_mul]
    omega
  · have hg := rescale_nat (M := M) (m := m) (x.val + 1)
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] at hg
    rw [hg, rescale, Nat.cast_sub hl, add_sub_cancel]

lemma displacement (x : ZMod M) (u : Option Bool) :
    ∃ a : ℕ, a ≤ m/M+1 ∧
      rescale m (x + inc M u) = rescale m x + ↑a * inc m u := by
  rcases u with _ | (_|_)
  · exact ⟨0, Nat.zero_le _, by simp [inc]⟩
  · obtain ⟨a,ha,h⟩ := rescale_one (m := m) (x-1)
    rw [sub_add_cancel] at h
    exact ⟨a,ha,by simp only [inc, ← sub_eq_add_neg, mul_neg, mul_one]; exact eq_sub_of_add_eq h.symm⟩
  · obtain ⟨a,ha,h⟩ := rescale_one (m := m) x
    exact ⟨a,ha,by simpa [inc] using h⟩

def grid (m : ℕ) (x : Torus n M) : Torus n m := fun i => rescale m (x i)

variable {s : ℝ} {f : Torus n m → X}

theorem transfer (h : Lengths f s) (hM : 2 ∣ M) (hm : 2 ∣ m) :
    Lengths (f ∘ grid (M := M) m) (↑(m/M+1 : ℕ) * s) := by
  constructor
  · intro x j
    have he : grid m (x + axis M j) = grid m x + axis m j := by
      funext i
      by_cases hi : i = j
      · subst i; simp [grid, axis, rescale_half hM hm]
      · simp [grid,axis,hi]
    simpa only [Function.comp_apply, he] using (show
        1 ≤ ‖f (grid m (x + axis M j)) - f (grid m x)‖ by rw [he]; exact h.far _ _)
  intro x u
  choose a ha he using fun i => displacement (m := m) (x i) (u i)
  let p (t : ℕ) : Torus n m := fun i => rescale m (x i) + ↑(min t (a i)) * inc m (u i)
  have stepP (t : ℕ) :
      p (t+1) = p t + ternary m (fun i => if t < a i then u i else none) := by
    funext i
    by_cases hi : t < a i
    · simp [p,ternary,hi,min_eq_left hi.le, add_mul,add_assoc]
    · have hl : a i ≤ t := le_of_not_gt hi
      simp [p, ternary,hi, min_eq_right hl, min_eq_right (Nat.le_succ_of_le hl), inc]
  have path (t : ℕ) : ‖f (p t) - f (grid m x)‖ ≤ (t:ℝ)*s := by
    induction t with
    | zero =>
      have hh : p 0 = grid m x := by funext i; simp [p,grid]
      simp [hh]
    | succ t ih =>
      refine (norm_sub_le_norm_sub_add_norm_sub _ (f (p t)) _).trans ?_
      rw [stepP, Nat.cast_succ, add_mul, one_mul, add_comm ((t:ℝ)*s)]
      exact add_le_add (h.near _ _) ih
  have hend : grid m (x + ternary M u) = p (m/M+1) := by
    funext i
    simpa only [p,grid,Pi.add_apply,ternary,min_eq_right (ha i)] using he i
  simp only [Function.comp_apply, hend]
  exact path _

variable [NeZero m]
/-- One numerical argument covers any finite law supported on ternary steps. -/
theorem necessary {q Γ : ℝ} (hq : 2 ≤ q) (hg : 0 ≤ Γ) (hs : 0 ≤ s)
    (h : Lengths f s) {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (law : Ω → Fin n → Option Bool)
    (hb : long q f ^ (1/q) ≤ Γ * m * (𝔼 u, cost q f (ternary m (law u))) ^ (1/q)) :
    (n:ℝ) ^ (1/q) ≤ Γ * m * s := by
  have hp : 0 < q := by linarith
  have hl : (n:ℝ) ≤ long q f := by
    rw [long, show (n:ℝ) = ∑ _ : Fin n, (1:ℝ) by simp]
    apply sum_le_sum
    intro j _
    apply le_expect univ_nonempty
    intro x _
    simpa using Real.rpow_le_rpow zero_le_one (h.far x j) hp.le
  have hu : (𝔼 u, cost q f (ternary m (law u))) ≤ s^q := by
    apply expect_le univ_nonempty
    intro u _
    apply expect_le univ_nonempty
    intro x _
    exact Real.rpow_le_rpow (norm_nonneg _) (h.near x _) hp.le
  refine (Real.rpow_le_rpow (by positivity) hl (by positivity : 0 ≤ 1/q)).trans
    (hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  have ht := Real.rpow_le_rpow (expect_nonneg fun u _ => cost_nonneg _ _ _) hu
    (by positivity : 0 ≤ 1/q)
  rwa [← Real.rpow_mul hs, mul_one_div_cancel hp.ne', Real.rpow_one] at ht

end SharpMetricCotype.Endpoint
