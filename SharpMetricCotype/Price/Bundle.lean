import SharpMetricCotype.Price.Pool
import SharpMetricCotype.Endpoint.Piece

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Endpoint

structure FinitePiece (n m : ℕ) (q C s : ℝ) extends Piece n m q C s where
  [finite : FiniteDimensional ℝ X]

attribute [instance] FinitePiece.finite

variable {S : Type} [Fintype S] {n m k K : ℕ} {q r w C A s : ℝ}

def bundle {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [Norm E] (core : NormedSpace.Core ℝ E)
    (hc : ∀ (k : ℕ) (v : Fin k → E), (∑ i, ‖v i‖ ^ q) ^ (1/q) ≤
      C * 𝔼 σ : Cube k, ‖∑ j, if σ j then v j else -v j‖)
    (f : Torus n m → E)
    (hf : ∀ x j, 1 ≤ ‖f (x + axis m j) - f x‖)
    (hs : ∀ x u, ‖f (x + ternary m u) - f x‖ ≤ s) : FinitePiece n m q C s := by
  letI : NormedAddCommGroup E := NormedAddCommGroup.ofCore core
  letI : NormedSpace ℝ E := NormedSpace.ofCore core
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℝ _
  exact { X := E, cot := hc, f := f, lengths := ⟨hf,hs⟩ }

def total (r w : ℝ) (K : ℕ) (N : ℕ → (S → ℝ) → ℝ) (V : (S → ℝ) → ℝ) (μ : S → ℝ) :=
  pool r K (fun j => N j μ) + w * V μ

variable {V : (S → ℝ) → ℝ} {N : ℕ → (S → ℝ) → ℝ}

structure Auxiliary (V : (S → ℝ) → ℝ) : Prop where
  nn : ∀ μ, 0 ≤ V μ
  add : ∀ μ ν, V (μ+ν) ≤ V μ + V ν
  smul : ∀ (a : ℝ) μ, V (a • μ) = |a| * V μ
  sep : ∀ μ, V μ = 0 → μ = 0

theorem variation : Auxiliary (tv (S:=S)) := ⟨tv_nn,tv_add,tv_smul,tv_eq_zero⟩

omit [Fintype S] in
theorem pool_nn (hr : 0 < r) (hr' : r < 1) (h : Seminorms N) (μ : S → ℝ) :
    0 ≤ pool r K (fun j => N j μ) := by
  have := sub_pos.mpr hr'
  exact add_nonneg (sum_nonneg fun j _ => mul_nonneg (by positivity) (h.nn j μ))
    (mul_nonneg (by positivity) (h.nn K μ))

omit [Fintype S] in
theorem poolCore (K : ℕ) (hr : 0 < r) (hr' : r < 1) (hw : 0 < w)
    (h : Seminorms N) (v : Auxiliary V) :
    let _ : Norm (S → ℝ) := ⟨total r w K N V⟩
    NormedSpace.Core ℝ (S → ℝ) := by
  let _ : Norm (S → ℝ) := ⟨total r w K N V⟩
  have ht : 0 < 1-r := by linarith
  refine ⟨⟨fun μ => add_nonneg (pool_nn hr hr' h μ) (mul_nonneg hw.le (v.nn μ)),
    ?_,?_⟩,?_⟩
  · intro a μ
    change total r w K N V (a • μ) = ‖a‖ * total r w K N V μ
    simp only [total,pool,h.smul,v.smul,Real.norm_eq_abs,mul_add,mul_sum]
    congr 1
    · congr 1
      · exact sum_congr rfl fun _ _ => by ring
      · ring
    · ring
  · intro μ ν
    change total r w K N V (μ+ν) ≤ total r w K N V μ + total r w K N V ν
    unfold total pool
    rw [add_add_add_comm ((∑ j ∈ range K, r^j * N j μ) + r^K / (1-r)*N K μ)]
    refine add_le_add ?_ ((mul_le_mul_of_nonneg_left (v.add μ ν) hw.le).trans_eq (mul_add _ _ _))
    rw [add_add_add_comm (∑ j ∈ range K, r^j * N j μ),← sum_add_distrib]
    exact add_le_add (sum_le_sum fun j _ =>
      (mul_le_mul_of_nonneg_left (h.add j μ ν) (by positivity : 0 ≤ r^j)).trans_eq (mul_add _ _ _))
      ((mul_le_mul_of_nonneg_left (h.add K μ ν)
        (by positivity : 0 ≤ r^K/(1-r))).trans_eq (mul_add _ _ _))
  · intro μ
    constructor
    · intro hμ
      change total r w K N V μ = 0 at hμ
      apply v.sep
      unfold total at hμ
      have hi := pool_nn (K:=K) hr hr' h μ
      nlinarith [v.nn μ]
    · rintro rfl
      change total r w K N V 0 = 0
      have hn (i : ℕ) : N i 0 = 0 := by simpa using h.smul i 0 0
      have hv : V 0 = 0 := by simpa using v.smul 0 0
      simp [total,pool,hn,hv]

end SharpMetricCotype.Price
