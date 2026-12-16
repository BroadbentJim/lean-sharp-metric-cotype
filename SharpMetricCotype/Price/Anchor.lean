import SharpMetricCotype.Price.Channel

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open MeasureTheory
namespace Noise
variable {I : Type} {A L τ : ℝ}

def branch (hl : 2 < L) (ht : 0 < τ) (x : ℝ) :=
  (Grids.flat hl ht (P:=Grids.factor L*τ) rfl x).choose

def pick (hl : 2 < L) (ht : 0 < τ) (c : I → ℝ) : I → Bool := fun i => branch hl ht (c i)

def change (hl : 2 < L) (ht : 0 < τ) (c x : I → ℝ) :=
  fun i => Grids.raw (Grids.factor L*τ) L τ (branch hl ht (c i)) (x i)

lemma change_bound (hl : 2 < L) (ht : 0 < τ) (c x : I → ℝ) (i : I) :
    |change hl ht c x i - x i| ≤ 2*Grids.factor L*τ := by
  rw [mul_assoc]
  exact Grids.movement hl ht rfl _ _

lemma flat (hl : 2 < L) (ht : 0 < τ) {c x y : I → ℝ} (i : I)
    (hi : |x i - c i| ≤ τ) (hy : |y i - x i| ≤ τ) :
    change hl ht c x i = change hl ht c y i := by
  have h := (Grids.flat hl ht (P:=Grids.factor L*τ) rfl (c i)).choose_spec
  exact (h (x i) (by linarith)).trans (h (y i) ((abs_sub_le _ (x i) _).trans (by linarith))).symm

lemma increment (hl : 2 < L) (ht : 0 < τ) (c x y : I → ℝ) (i : I) :
    |change hl ht c y i - change hl ht c x i| ≤ L * |y i - x i| := by
  have hp := (Grids.geometry hl ht (P:=Grids.factor L*τ) rfl).1
  have h := Grids.joint hl hp τ (x i) (y i)
  exact le_trans (single_le_sum (f:=fun b : Bool => |Grids.raw (Grids.factor L*τ) L τ b (y i)-Grids.raw (Grids.factor L*τ) L τ b (x i)|) (fun _ _ => abs_nonneg _) (mem_univ (branch hl ht (c i)))) h

open Channel

theorem anchor [Fintype I] {R : Channel A} (ha : 0 ≤ A) (hl : 2 < L) (ht : 0 < τ)
    {x c : I → ℝ} {s : ℕ} {M : ℝ}
    (hs : (univ.filter (fun i => τ < |x i-c i|)).card ≤ s)
    (hM : A*L*Real.sqrt s ≤ M) (hM' : 2/τ ≤ M)
    {P : (I → R.Z) → ℝ} (hm : Measurable P) (hp : ∀ z, |P z| ≤ 1)
    (y : I → ℝ) {v : ℝ} (hv : 0 ≤ v) (hy : ∀ i, |y i-x i| ≤ v) :
    |R.mean (change hl ht c y) P - R.mean (change hl ht c x) P| ≤ M*v := by
  have h0 : 0 ≤ M := le_trans (by positivity) hM
  by_cases h : v ≤ τ
  · apply Channel.translate hm hp (mul_nonneg h0 hv)
    let T := univ.filter fun i => τ < |x i-c i|
    let d := fun i => (A*|change hl ht c y i - change hl ht c x i|)^2
    have he (i : I) (_ : i ∈ univ) (hi : i ∉ T) : d i = 0 := by
      have hh : |x i - c i| ≤ τ := le_of_not_gt fun hf => hi (mem_filter.mpr ⟨mem_univ _,hf⟩)
      simp [d,flat hl ht i hh ((hy i).trans h)]
    rw [← sum_subset (subset_univ T) he]
    have hb (i : I) : d i ≤ (A*(L*v))^2 := by
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
        ((increment hl ht c x y i).trans (mul_le_mul_of_nonneg_left (hy i) (by positivity))) ha) _
    refine (sum_le_sum fun i _ => hb i).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs : (T.card:ℝ) ≤ s) (sq_nonneg _)).trans ?_
    have hh := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hM hv) 2
    rw [mul_pow (A*L*_),mul_pow (A*L),Real.sq_sqrt (by positivity)] at hh
    exact le_trans (le_of_eq (by ring)) hh
  · refine (abs_sub _ _).trans ((add_le_add (mean_bound hm hp _) (mean_bound hm hp _)).trans ?_)
    have h1 := (div_le_iff₀ ht).mp hM'
    nlinarith

end Noise

end SharpMetricCotype.Price
