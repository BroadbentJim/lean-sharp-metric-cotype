import SharpMetricCotype.Price.Draw
import SharpMetricCotype.Weight

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

namespace Face
variable {a p k : ℕ}

def score (σ : Cube k) (d : Draws a p k) : ℝ :=
  ∑ i, 2*((p:ℝ)+1)*sign (σ i)*tag (d i)

variable [NeZero a]

theorem pairing (σ : Cube k) (f : Draws a p k → ℝ)
    (g : Draws a p k → Fin k → Bool → ℝ)
    (hf : ∀ d i j b, f (Function.update d i (.inl (j,b))) = g d i b) :
    (𝔼 d, score σ d * f d) = 𝔼 d, ∑ i, sign (σ i)*(g d i true - g d i false) := by
  simp only [score,sum_mul,expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [replace_draw i (fun d => 2*((p:ℝ)+1)*sign (σ i)*tag (d i)*f d)]
  refine expect_congr rfl fun d _ => ?_
  simp only [Function.update_self,mul_assoc,← mul_expect]
  rw [tag_mean (fun u => f (Function.update d i u)) (g d i) (hf d i)]
  field_simp

theorem variance (σ : Cube k) :
    (𝔼 d : Draws a p k, score σ d ^ 2) = 4*((p:ℝ)+1)*k := by
  let g (d : Draws a p k) (i : Fin k) (b : Bool) :=
    score σ d + 2*((p:ℝ)+1)*sign (σ i)*(sign b - tag (d i))
  have hg (d : Draws a p k) (i : Fin k) (j : Fin (2*a)) (b : Bool) :
      score σ (Function.update d i (Sum.inl (j,b))) = g d i b := by
    dsimp only [g,score]
    rw [← sub_eq_iff_eq_add', ← sum_sub_distrib,sum_eq_single i]
    · simp [tag,mul_sub]
    · intro l _ hl; simp [Function.update_of_ne hl]
    · simp
  have ht (d : Draws a p k) (i : Fin k) :
      sign (σ i)*(g d i true - g d i false) = 4*((p:ℝ)+1) := by
    dsimp [g]
    cases σ i <;> simp [sign] <;> ring
  simp only [sq,pairing σ (score σ) g hg,ht,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Fintype.expect_const]
  ring

theorem firstMoment (σ : Cube k) :
    (𝔼 d : Draws a p k, |score σ d|) ≤ 2*Real.sqrt (((p:ℝ)+1)*k) := by
  have h := Lower.jensen_ge_two (q:=2) le_rfl (fun d : Draws a p k => |score σ d|)
    (fun _ => abs_nonneg _)
  simp only [Real.rpow_two,sq_abs,variance,← Real.sqrt_eq_rpow] at h
  rw [mul_assoc,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num] at h
  exact h

end Face

end SharpMetricCotype.Price
