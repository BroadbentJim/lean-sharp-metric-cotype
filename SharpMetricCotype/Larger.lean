module

public import SharpMetricCotype.Upper

@[expose] public section
noncomputable section
namespace SharpMetricCotype
open MeasureTheory ProbabilityTheory Finset Enflo
open scoped ENNReal BigOperators
universe u
variable {X : Type u} [NormedAddCommGroup X]
  {k n m d s : ℕ} {q C : ℝ}

variable {M : ℕ} [NeZero m]
def liftIndex (m M a : ℕ) := a * (M/2) / m
def roundGrid (M : ℕ) (a : ZMod m) : ZMod M := 2 * ↑(liftIndex m M a.val)

theorem grid_cast (he : 4 ∣ M) (a : ℕ) :
    roundGrid M (a : ZMod m) = 2 * ↑(liftIndex m M a) := by
  have hv : m > 0 := NeZero.pos m
  rw [roundGrid, ZMod.val_natCast]
  have hi : liftIndex m M a = liftIndex m M (a%m) + (a/m)*(M/2) := by
    unfold liftIndex
    conv_lhs => lhs; lhs; rw [← Nat.mod_add_div a m]
    rw [add_mul,mul_assoc,Nat.add_mul_div_left _ _ hv]
  rw [hi,Nat.cast_add,mul_add,Nat.cast_mul,mul_left_comm (2 : ZMod M) (↑(a/m : ℕ)),
    show (2:ZMod M) * ↑(M/2 : ℕ) = 0 by
      simpa only [Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_self] using
        congrArg (fun r : ℕ => (r:ZMod M)) (show 2*(M/2) = M by omega),
    mul_zero,add_zero]

theorem grid_half (hm : 4 ∣ m) (he : 4 ∣ M) (x : ZMod m) :
    roundGrid M (x + ((m/2 : ℕ) : ZMod m)) = roundGrid M x + ↑(M/2 : ℕ) := by
  have hv : m > 0 := NeZero.pos m
  have hh : (m/2)*(M/2) = m*(M/4) := by
    conv_rhs => lhs; rw [show m = (m/2)*2 by omega]
    rw [mul_assoc,show 2*(M/4) = M/2 by omega]
  have hc : (2:ZMod M) * ↑(M/4 : ℕ) = ↑(M/2 : ℕ) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      congrArg (fun r : ℕ => (r:ZMod M)) (show 2*(M/4) = M/2 by omega)
  have hg := grid_cast (m := m) he (x.val + m/2)
  rw [Nat.cast_add, ZMod.natCast_zmod_val] at hg
  rw [hg,roundGrid,liftIndex,liftIndex,add_mul,hh,Nat.add_mul_div_left _ _ hv,
    Nat.cast_add,mul_add,hc]

def roundSize (M : ℕ) (x : ZMod m) :=
  liftIndex m M (x.val+1) - liftIndex m M x.val

theorem grid_inc (he : 4 ∣ M) (x : ZMod m) :
    roundGrid M (x+1) - roundGrid M x = 2 * (roundSize M x : ZMod M) := by
  have hg := grid_cast (m := m) he (x.val+1)
  rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val] at hg
  have hl : liftIndex m M x.val ≤ liftIndex m M (x.val+1) :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
  rw [hg, roundGrid, roundSize,Nat.cast_sub hl,mul_sub]

theorem size_bound (hle : m ≤ M) (x : ZMod m) :
    (roundSize M x : ℝ) ≤ 2*(M:ℝ)/m := by
  have hv : 0 < m := NeZero.pos m
  have hl : liftIndex m M x.val ≤ liftIndex m M (x.val+1) :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
  have ha := Nat.div_add_mod (x.val*(M/2)) m
  have hb := Nat.mul_div_le ((x.val+1)*(M/2)) m
  rw [add_mul,one_mul] at hb
  have ht := Nat.mod_lt (x.val*(M/2)) hv
  have hu : roundSize M x * m ≤ 2*M := by
    rw [roundSize,Nat.sub_mul,mul_comm _ m,mul_comm (liftIndex m M x.val) m]
    unfold liftIndex
    rw [add_mul,one_mul]
    omega
  apply (le_div_iff₀ (by exact_mod_cast NeZero.pos m : 0 < (m:ℝ))).mpr
  exact_mod_cast hu

def rounded (M : ℕ) (z : Torus n m) : Torus n M := fun i => roundGrid M (z i)

theorem rounded_axis (hm : 4 ∣ m) (he : 4 ∣ M) (z : Torus n m) (j : Fin n) :
    rounded M (z + axis m j) - rounded M z = axis M j := by
  funext i
  by_cases h : i = j
  · subst i; simp [rounded,axis,grid_half hm he]
  · simp [rounded,axis,h]

def before (m : ℕ) (ε : Cube n) : Torus n m := fun j => if ε j then 0 else 1

theorem rounded_step (he : 4 ∣ M) (z : Torus n m) (ε : Cube n) :
    rounded M (z + before m ε + step m ε) - rounded M (z + before m ε) =
      evenStep M (fun i => roundSize M (z i)) ε := by
  funext i
  cases h : ε i
  · simpa [rounded,before,step,h,evenStep] using congrArg Neg.neg (grid_inc he (z i))
  · simpa [rounded,before,step,h,evenStep] using grid_inc he (z i)

variable [NeZero M]
theorem mean_round (f : Torus n M → X) (v : Torus n m) :
    (𝔼 x, cost q (fun z => f (x + rounded M z)) v) =
      𝔼 z, cost q f (rounded M (z+v) - rounded M z) := by
  unfold cost
  rw [expect_comm]
  apply expect_congr rfl
  intro z _
  have ht := mean_shift (rounded M z)
    (fun x => ‖f (x+(rounded M (z+v)-rounded M z)) - f x‖^q)
  simpa only [add_assoc,add_sub_cancel] using ht

theorem mean_short_round (hq : 1 ≤ q) (hle : m ≤ M) (he : 4 ∣ M) (f : Torus n M → X) :
    (𝔼 x, short q (fun z : Torus n m => f (x + rounded M z))) ≤
      (2*(M:ℝ)/m)^q * (3^q * (short q f + short q f)) := by
  have hi (ε : Cube n) :
      (𝔼 x, cost q (fun z => f (x + rounded M z)) (step m ε)) =
        𝔼 z : Torus n m, cost q f (evenStep M (fun i => roundSize M (z i)) ε) := by
    rw [mean_round,← mean_shift (before m ε)]
    simp_rw [rounded_step he]
  unfold short
  rw [expect_comm]
  simp_rw [hi]
  rw [expect_comm]
  apply expect_le univ_nonempty
  intro z _
  have hr := disp_cost hq f (by positivity : 0 ≤ 2*(M:ℝ)/m)
    (fun i => (roundSize M (z i) : ℤ)) (fun i => by simpa using size_bound hle (z i))
  have hx (ε : Cube n) : displacement M (fun i => (roundSize M (z i) : ℤ)) ε =
      evenStep M (fun i => roundSize M (z i)) ε := by
    ext i; simp [displacement,evenStep]
  simp_rw [hx] at hr
  exact hr

theorem Admissible.larger (hq : 1 ≤ q) (hm : 4 ∣ m) (he : 4 ∣ M) (hle : m ≤ M)
    (hC : 0 ≤ C) (h : Admissible X q n m C) :
    Admissible X q n M (C * 2^q * 3^q * 2) := by
  intro f
  have hp := expect_le_expect (s := univ) (fun x : Torus n M => fun _ =>
    h (fun z => f (x + rounded M z)))
  have hl (j : Fin n) :
      (𝔼 x, cost q (fun z => f (x + rounded M z)) (axis m j)) = cost q f (axis M j) := by
    rw [mean_round]
    simp_rw [rounded_axis hm he]
    exact Fintype.expect_const _
  unfold long at hp
  rw [expect_sum_comm, ← mul_expect] at hp
  simp_rw [hl] at hp
  refine hp.trans ((mul_le_mul_of_nonneg_left (mean_short_round hq hle he f)
    (by positivity : 0 ≤ C*(m:ℝ)^q)).trans ?_)
  rw [Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity : 0 ≤ (M:ℝ))]
  have hne : (m:ℝ)^q ≠ 0 := (Real.rpow_pos_of_pos (by exact_mod_cast NeZero.pos m : 0 < (m:ℝ)) q).ne'
  exact le_of_eq (by field_simp; ring)

/-- All sufficiently large multiples of four. Both constants are chosen
before the Banach space, the dimension, the side length and the map. -/
theorem uniform_threshold {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ q C : ℝ, 2 ≤ q → 0 ≤ C → ∃ Γ : ℝ, 0 < Γ ∧
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
        HasCotype X q C → ∀ (n M : ℕ) [NeZero M], 0 < n → 4 ∣ M →
        A * (n:ℝ)^(1/2 + δ) ≤ (M:ℝ) → ∀ f : Torus n M → X,
        long q f ^ (1/q) ≤ Γ * M * short q f ^ (1/q) := by
  obtain ⟨p,hp,A,hA,hchoose⟩ := choose_scale hδ
  refine ⟨A,hA,?_⟩
  intro q C hq hC
  let B := smoothCost p q C
  have hB : 1 ≤ B := (smoothCost_bound p hC q).1
  have hB0 : 0 < B := by linarith
  let K := ((3:ℝ)^q * (3*B))^p
  have hK : 0 < K := by unfold K; positivity
  refine ⟨(K*2^q*3^q*2)^(1/q),by positivity,?_⟩
  intro X _ _ _ hc n M _ hn he hM f
  obtain ⟨t,ht,ht',hn',hm⟩ := hchoose n hn
  have hle : side p t p ≤ M := by exact_mod_cast hm.trans hM
  have : NeZero (side p t p) := ⟨(side_pos (by omega : 0 < t) p p).ne'⟩
  have hs := iterate hq hB (smoothing hq hC hc p hp) ht ht' p le_rfl
  have hoc : Admissible X q n (side p t p) K := hs.pad (by linarith) hn'
  exact (hoc.larger (by linarith) (side_four _ _ _) he hle hK.le).norm
    (by linarith) (by positivity) f

/-- All sufficiently large multiples of four. Both constants are chosen
before the Banach space, the dimension, the side length and the map. -/
theorem upper_all {δ : ℝ} (hq : 2 ≤ q) (hδ : 0 < δ) (hC : 0 ≤ C) :
    ∃ A Γ : ℝ, 0 < A ∧ 0 < Γ ∧
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
        HasCotype X q C → ∀ (n M : ℕ) [NeZero M], 0 < n → 4 ∣ M →
        A * (n:ℝ)^(1/2 + δ) ≤ (M:ℝ) → ∀ f : Torus n M → X,
        long q f ^ (1/q) ≤ Γ * M * short q f ^ (1/q) := by
  obtain ⟨A,hA,hs⟩ := uniform_threshold.{u} hδ
  obtain ⟨Γ,hΓ,h⟩ := hs q C hq hC
  exact ⟨A,Γ,hA,hΓ,h⟩

end SharpMetricCotype
