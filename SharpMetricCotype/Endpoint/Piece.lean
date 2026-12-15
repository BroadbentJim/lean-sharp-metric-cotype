import SharpMetricCotype.Endpoint.Assembly
import SharpMetricCotype.Endpoint.Support
import SharpMetricCotype.Endpoint.Levels

/-! The norm on the full signed-measure space is installed only at the final step. -/
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

open Lower
variable {q C s : ℝ} {n m : ℕ}

def bundle {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [Norm E] (core : NormedSpace.Core ℝ E)
    (hc : ∀ (k : ℕ) (v : Fin k → E), (∑ i, ‖v i‖ ^ q) ^ (1/q) ≤
      C * 𝔼 σ : Cube k, ‖∑ j, if σ j then v j else -v j‖)
    (f : Torus n m → E)
    (hf : ∀ x j, 1 ≤ ‖f (x + axis m j) - f x‖)
    (hs : ∀ x u, ‖f (x + ternary m u) - f x‖ ≤ s) : Piece n m q C s := by
  letI : NormedAddCommGroup E := NormedAddCommGroup.ofCore core
  letI : NormedSpace ℝ E := NormedSpace.ofCore core
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℝ _
  exact { X := E, cot := hc, f := f, lengths := ⟨hf,hs⟩ }

variable {S : Type} [Fintype S]

theorem tv_add (μ ν : S → ℝ) : tv (μ+ν) ≤ tv μ + tv ν := by
  simp only [tv, Pi.add_apply, ← sum_add_distrib]
  exact sum_le_sum fun i _ => abs_add_le _ _

theorem tv_smul (a : ℝ) (μ : S → ℝ) : tv (a • μ) = |a| * tv μ := by
  simp [tv, abs_mul, mul_sum]

theorem tv_eq_zero (μ : S → ℝ) (h : tv μ = 0) : μ = 0 := by
  funext i
  have hi : |μ i| ≤ tv μ :=
    single_le_sum (f := fun i => |μ i|) (fun _ _ => abs_nonneg _) (mem_univ i)
  exact abs_eq_zero.mp (le_antisymm (hi.trans h.le) (abs_nonneg _))


structure Seminorms (N : ℕ → (S → ℝ) → ℝ) : Prop where
  nn : ∀ i μ, 0 ≤ N i μ
  add : ∀ i μ ν, N i (μ+ν) ≤ N i μ + N i ν
  smul : ∀ i (c : ℝ) μ, N i (c • μ) = |c| * N i μ

variable {r w : ℝ} {T : ℕ} {N : ℕ → (S → ℝ) → ℝ}

lemma Seminorms.nn_total (h : Seminorms N) (hw : 0 < w) (hr : 0 < r)
    (μ : S → ℝ) : 0 ≤ totalNorm w r T N μ :=
  add_nonneg (mul_nonneg hw.le (tv_nn _)) (series_nn hr.le T (fun i => h.nn i μ))

lemma Seminorms.add_total (h : Seminorms N) (hw : 0 < w) (hr : 0 < r)
    (μ ν : S → ℝ) : totalNorm w r T N (μ+ν) ≤ totalNorm w r T N μ + totalNorm w r T N ν := by
  unfold totalNorm series
  rw [add_add_add_comm, ← mul_add, ← sum_add_distrib]
  refine add_le_add (mul_le_mul_of_nonneg_left (tv_add μ ν) hw.le) (sum_le_sum ?_)
  intro i _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h.add i μ ν) (pow_nonneg hr.le _)

lemma Seminorms.smul_total (h : Seminorms N) (a : ℝ) (μ : S → ℝ) :
    totalNorm w r T N (a • μ) = |a| * totalNorm w r T N μ := by
  simp only [totalNorm,series,tv_smul,h.smul,mul_add,mul_sum]
  congr 1
  · ring
  exact sum_congr rfl fun i _ => by ring

lemma Seminorms.definite (h : Seminorms N) (hw : 0 < w) (hr : 0 < r)
    (μ : S → ℝ) : totalNorm w r T N μ = 0 ↔ μ = 0 := by
  constructor
  · intro h0
    have hh := series_nn hr.le T (fun i => h.nn i μ)
    unfold totalNorm at h0
    apply tv_eq_zero
    exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith : w * tv μ ≤ 0) hw) (tv_nn _)
  · rintro rfl
    simpa using h.smul_total (T := T) (w := w) (r := r) 0 (0 : S → ℝ)

variable [NeZero m]

theorem build_piece (N : ℕ → (Torus n m → ℝ) → ℝ) (h : Seminorms N)
    (hw : 0 < w) (hr : 0 < r) (a : ℝ) (ha : 0 ≤ a)
    (hc : ∀ k (v : Fin k → Torus n m → ℝ),
      (∑ i, totalNorm w r T N (v i) ^ q) ^ (1/q) ≤ C * signed v (totalNorm w r T N))
    (hf : ∀ x j, 1 ≤ a * totalNorm w r T N (delta (x + axis m j) - delta x))
    (hs : ∀ x u, a * totalNorm w r T N (delta (x + ternary m u) - delta x) ≤ s) :
    Nonempty (Piece n m q C s) := by
  let : Norm (Torus n m → ℝ) := ⟨totalNorm w r T N⟩
  have core : NormedSpace.Core ℝ (Torus n m → ℝ) :=
    ⟨⟨h.nn_total hw hr, h.smul_total, h.add_total hw hr⟩,h.definite hw hr⟩
  refine ⟨bundle core hc (fun x => a • delta x) ?_ ?_⟩
  · intro x j
    change 1 ≤ totalNorm w r T N (a • _ - a • _)
    rw [← smul_sub,h.smul_total,abs_of_nonneg ha]
    apply hf
  · intro x u
    change totalNorm w r T N (a • _ - a • _) ≤ s
    rw [← smul_sub,h.smul_total,abs_of_nonneg ha]
    apply hs

end SharpMetricCotype.Endpoint
