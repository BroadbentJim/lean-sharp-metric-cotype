module

public import SharpMetricCotype.MeasureNorm

@[expose] public section
/-! A finite-dimensional cotype space for each finite distance matrix.
Distances are needed only on pairs admitting a sharp Lipschitz test. -/
noncomputable section
namespace SharpMetricCotype.Lower
open Finset Enflo MeasureTheory
open scoped BigOperators
variable {S : Type} [Fintype S] {d : S → S → ℝ} {α q r : ℝ}

def free (S : Type) [Fintype S] : Submodule ℝ (S → ℝ) where
  carrier := {f | ∑ x, f x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    simp [sum_add_distrib,hx,hy]
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq] at *
    simp [← mul_sum,hx]

open Classical in
def delta (x : S) : S → ℝ := fun i => if i = x then 1 else 0

theorem delta_sum (x : S) : ∑ i, delta x i = 1 := by classical simp [delta]

def embed (z x : S) : free S :=
  ⟨delta x - delta z, by
    change ∑ i, (delta x - delta z) i = 0
    simp [sum_sub_distrib, delta_sum]⟩

theorem pair_delta (x y : S) (g : S → ℝ) :
    pair (delta x - delta y) g = g x - g y := by
  classical
  simp [pair, delta, sub_mul, sum_sub_distrib, ite_mul]

def Detected (d : S → S → ℝ) (x y : S) (r : ℝ) : Prop :=
  d x y ≤ r ∧ ∃ h : S → ℝ, (∀ i, 0 ≤ h i ∧ h i ≤ r) ∧
    (∀ i j, |h i - h j| ≤ d i j) ∧ h x = r ∧ h y = 0

theorem P_delta (hd : ∀ x y, 0 ≤ d x y) {x y : S} (hr : 0 < r)
    (h : Detected d x y r) {u : ℝ} (hu : 0 ≤ u) :
    P d u (delta x - delta y) = min 1 (u*r) := by
  obtain ⟨hle,f,hf,hf',hx,hy⟩ := h
  obtain ⟨g,hg,he,_⟩ := maximiser hd hu (delta x - delta y)
  apply le_antisymm
  · rw [← he, pair_delta]
    refine le_min ?_ ((le_abs_self _).trans ((hg.2 x y).trans (mul_le_mul_of_nonneg_left hle hu)))
    linarith [(abs_le.mp (hg.1 x)).2, (abs_le.mp (hg.1 y)).1]
  let k := min 1 (u*r) / r
  have hk : 0 ≤ k := by unfold k; positivity
  have hk' : k ≤ u := (div_le_iff₀ hr).mpr (min_le_right _ _)
  have heq : k*r = min 1 (u*r) := div_mul_cancel₀ _ hr.ne'
  let v (i : S) := k * f i - 1/2
  have hv : TestAt d u v := by
    constructor
    · intro i
      unfold v
      have h1 := mul_nonneg hk (hf i).1
      have h2 := mul_le_mul_of_nonneg_left (hf i).2 hk
      rw [heq] at h2
      rw [abs_le]
      constructor <;> linarith [min_le_left (1:ℝ) (u*r)]
    intro i j
    unfold v
    rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_nonneg hk]
    exact mul_le_mul hk' (hf' i j) (abs_nonneg _) hu
  have hh := pair_le hd hu (delta x - delta y) hv
  rw [pair_delta] at hh
  simpa [v,hx,hy,heq] using hh

def scale (α : ℝ) := mass α (fun u => min 1 u)

theorem W_delta (hd : ∀ x y, 0 ≤ d x y) {x y : S} (hr : 0 < r)
    (h : Detected d x y r) (α : ℝ) :
    W d α (delta x - delta y) = r^α * scale α := by
  unfold scale
  rw [← mass_scale α hr]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [P_delta hd hr h (le_of_lt hu)]

structure Model (S : Type) (d : S → S → ℝ) (q : ℝ) where
  X : Type
  [group : NormedAddCommGroup X]
  [space : NormedSpace ℝ X]
  [complete : CompleteSpace X]
  cot : HasCotype X q Real.pi
  f : S → X
  dist : ∀ x y r, 0 < r → Detected d x y r →
    ‖f x - f y‖ = r ^ (1-2/q) * scale (1-2/q)

attribute [instance] Model.group Model.space Model.complete

theorem free_signed {n : ℕ} (v : Fin n → free S) (ε : Cube n) :
    ((rademacherSum v ε : free S) : S → ℝ) =
    rademacherSum (fun i => (v i : S → ℝ)) ε := by
  change (free S).subtype (∑ i, if ε i then v i else -v i) = _
  rw [map_sum, rademacherSum]
  apply sum_congr rfl
  intro i _
  split <;> rfl

def pack {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [Norm E] (core : NormedSpace.Core ℝ E)
    (hc : ∀ (n : ℕ) (v : Fin n → E), (∑ i, ‖v i‖ ^ q) ^ (1/q) ≤
      Real.pi * ((∑ ε : Cube n, ‖∑ i, if ε i then v i else -v i‖ ^ q) / (2:ℝ)^n) ^ (1/q))
    (f : S → E) (hf : ∀ x y r, 0 < r → Detected d x y r →
      ‖f x - f y‖ = r ^ (1-2/q) * scale (1-2/q)) : Model S d q := by
  letI : NormedAddCommGroup E := NormedAddCommGroup.ofCore core
  letI : NormedSpace ℝ E := NormedSpace.ofCore core
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℝ _
  exact { X := E, cot := hc, f := f, dist := hf }

def finiteModel (hd : ∀ x y, 0 ≤ d x y) (hd' : ∀ x y, x ≠ y → 1 ≤ d x y)
    (hq : 2 < q) (z : S) : Model S d q := by
  have hq' : 0 < q := by linarith
  have ha : 0 < 1-2/q := sub_pos.mpr ((div_lt_one hq').mpr hq)
  have hb : 1-2/q < 1 := sub_lt_self _ (by positivity)
  letI : Norm (free S) := ⟨fun μ => W d (1-2/q) μ⟩
  have core : NormedSpace.Core ℝ (free S) := by
    constructor
    · exact ⟨fun μ => W_nn hd _ _, fun c μ => W_smul hd _ c μ,
        fun μ ν => W_add hd ha hb z μ.property ν.property⟩
    intro μ
    exact (W_definite hd hd' ha hb μ.property).trans Submodule.coe_eq_zero
  refine pack core ?_ (embed z) ?_
  · intro n v
    have hh := W_cotype hd hq z (fun i => (v i : S → ℝ)) (fun i => (v i).property)
    simp_rw [← free_signed v] at hh
    rw [expect_eq_sum_div_card,card_univ] at hh
    simp only [Cube, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat] at hh
    exact hh
  intro x y r hr h
  change W d _ ((delta x - delta z) - (delta y - delta z)) = _
  rw [sub_sub_sub_cancel_right, W_delta hd hr h]

end SharpMetricCotype.Lower
