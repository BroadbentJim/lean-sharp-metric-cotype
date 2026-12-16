import SharpMetricCotype.Price.Bits
import SharpMetricCotype.Price.Variation

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

namespace Bits
open Endpoint
abbrev UnitBit := Set.Icc (0:ℝ) 1
abbrev origin : UnitBit := ⟨0,by simp⟩

variable {I : Type} [Fintype I] [DecidableEq I]

def mask (s : Finset I) (x y : I → UnitBit) : I → UnitBit :=
  fun i => if i ∈ s then x i else y i

def read (s : Finset I) (x : I → UnitBit) (z : I → Bool) :=
  (bitObs.tensor I).root (mask s x (fun _ => origin)) z ^ 2

theorem read_nonneg (s : Finset I) (x : I → UnitBit) (z : I → Bool) :
    0 ≤ read s x z := sq_nonneg _

theorem read_sum (s : Finset I) (x : I → UnitBit) : ∑ z, read s x z = 1 :=
  (bitObs.tensor I).unit _

def deterministic (b : Bool) : UnitBit :=
  if b then ⟨1,by simp⟩ else origin

lemma fixed (b z : Bool) :
    bitObs.root (deterministic b) z ^ 2 = if b = z then 1 else 0 := by
  cases b <;> cases z <;> norm_num [bitObs,bit,deterministic,origin]

def kernel (s t : Finset I) (c : I → UnitBit) (u : I → Bool) :=
  read t (mask s (fun i => deterministic (u i)) c)

lemma read_prod (s : Finset I) (x : I → UnitBit) (z : I → Bool) :
    read s x z = ∏ i, bitObs.root (if i ∈ s then x i else origin) (z i) ^ 2 := by
  simp [read,Observation.tensor,mask,← prod_pow]

lemma freeze (s t : Finset I) (x c : I → UnitBit) (z : I → Bool) :
    ∑ u, read s x u * kernel s t c u z = read t (mask s x c) z := by
  let F (i : I) (b : Bool) := bitObs.root (if i ∈ s then x i else origin) b ^ 2 *
    bitObs.root (if i ∈ t then (if i ∈ s then deterministic b else c i) else origin) (z i) ^ 2
  have he (i : I) : ∑ b, F i b =
      bitObs.root (if i ∈ t then mask s x c i else origin) (z i) ^ 2 := by
    by_cases ht : i ∈ t
    · by_cases hs : i ∈ s
      · simp [F,mask,ht,hs,fixed]
      · simp only [F,mask,ht,hs,ite_true,ite_false,← sum_mul,bitObs.unit,one_mul]
    · simp only [F,ht,ite_false,← sum_mul,bitObs.unit,one_mul]
  simp only [kernel,read_prod,← prod_mul_distrib]
  change (∑ u : I → Bool, ∏ i, F i (u i)) = _
  rw [← Fintype.prod_sum (κ := fun _ : I => Bool) F]
  exact prod_congr rfl fun i _ => he i

variable {S : Type} [Fintype S]

def mix (x : S → I → UnitBit) (μ : S → ℝ) (s : Finset I) (z : I → Bool) :=
  ∑ a, μ a * read s (x a) z

lemma contract (x : S → I → UnitBit) (μ : S → ℝ) (s t : Finset I) (c : I → UnitBit) :
    tv (mix (fun a => mask s (x a) c) μ t) ≤ tv (mix x μ s) := by
  have h (z : I → Bool) :
      mix (fun a => mask s (x a) c) μ t z = ∑ u, mix x μ s u * kernel s t c u z := by
    simp only [mix,← freeze,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
  unfold tv
  simp_rw [h]
  refine (sum_le_sum (fun z _ => abs_sum_le_sum_abs _ _)).trans_eq ?_
  rw [sum_comm]
  exact sum_congr rfl fun u _ => by
    simp only [abs_mul,kernel,abs_of_nonneg (read_nonneg _ _ _),← mul_sum,read_sum,mul_one]

lemma mix_bound (x : S → I → UnitBit) (μ : S → ℝ) (s : Finset I) :
    tv (mix x μ s) ≤ tv μ := by
  unfold tv mix
  refine (sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _)).trans_eq ?_
  rw [sum_comm]
  exact sum_congr rfl fun u _ => by
    simp only [abs_mul,abs_of_nonneg (read_nonneg _ _ _),← mul_sum,read_sum,mul_one]

end Bits

end SharpMetricCotype.Price
