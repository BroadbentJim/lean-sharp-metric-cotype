import SharpMetricCotype.Price.Counts

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Endpoint Bits
namespace Two
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] {l β r C : ℝ} {K : ℕ}

def width (d : ℕ) (l β r : ℝ) (K j : ℕ) :=
  if j < K then count l β r K j else d

def levels (x : S → I → UnitBit) (hr : 1 ≤ r) (l β : ℝ) (K j : ℕ) :=
  reading hr x (width (Fintype.card I) l β r K j)

lemma semi (x : S → I → UnitBit) (hr : 1 ≤ r) (l β : ℝ) (K : ℕ) :
    Seminorms (levels x hr l β K) :=
  ⟨fun _ => (read_seminorms hr x).nn _,fun _ => (read_seminorms hr x).add _,
    fun _ => (read_seminorms hr x).smul _⟩

theorem first [Nonempty S] (x : S → I → UnitBit) (hr : 1 ≤ r) (hl : 0 < l)
    (hu : l < 1) (hb : 0 < β) (hk : 0 < K) (hC : 0 ≤ C) (hc : Real.sqrt 2 = C*l)
    (k : ℕ) (μ : Fin k → S → ℝ) :
    (∑ i, total l β K (levels x hr l β K) tv (μ i) ^ (2:ℝ)) ^ (1/(2:ℝ)) ≤
      C * signed μ (total l β K (levels x hr l β K) tv) := by
  refine pool_cotype le_rfl hl hu hC hc hb.le (semi x hr l β K) variation
    (charges hl hu hb hk hc) μ (fun t _ ht => tv_weight_two μ t ht) ?_ ?_
  · intro t _ ht
    refine (weight_two μ t ht _).trans ?_
    simp only [levels,width,lt_self_iff_false,ite_false]
    exact full_bound hr x μ _
  intro t _ ht i hi
  refine (weight_two μ t ht _).trans ?_
  by_cases h : i+1 < K
  · simp only [levels,width,charge,hi,h,ite_true]
    refine (advance hr x μ (count_one hl hu hb hr hk (i+1))).trans ?_
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (count_step hl hu hb hr hk i) (by positivity))
      (expect_nonneg fun _ _ => tv_nn _)) _
  · simp only [levels,width,charge,h,ite_false,zero_mul,add_zero]
    exact full_bound hr x μ _

end Two

end SharpMetricCotype.Price
