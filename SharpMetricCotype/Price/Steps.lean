import SharpMetricCotype.Price.HigherPrice

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Endpoint Lower Filter Topology Real
variable {q C δ : ℝ} {K : ℕ}

def highDepth (q δ : ℝ) :=
  let w := q/2
  ⌈log (1+(w-1)/(2*w*δ))/log w⌉₊

lemma growth_eq (q : ℝ) (p : ℕ) :
    growth q p * (q/2-1) = q/2*((q/2)^p-1) := by
  induction p with
  | zero => simp [growth]
  | succ p ih =>
    rw [growth_succ,pow_succ]
    linarith only [congrArg (fun x => q/2*x) ih]

theorem highDepth_ok (hq : 2 < q) (hd : 0 < δ) :
    0 < highDepth q δ ∧ 1 ≤ 2*δ*growth q (highDepth q δ) := by
  let w := q/2
  have hw : 1 < w := by unfold w;linarith
  have hp := sub_pos.mpr hw
  have hl := Real.log_pos hw
  have ht : 1 < 1+(w-1)/(2*w*δ) := lt_add_of_pos_right _ (by positivity)
  have hh := Real.log_pos ht
  let k := highDepth q δ
  refine ⟨Nat.ceil_pos.mpr (div_pos hh hl),?_⟩
  have he : 1+(w-1)/(2*w*δ) ≤ w^k := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow]
    exact (div_le_iff₀ hl).mp (Nat.le_ceil _)
  have h1 := (div_le_iff₀ (by positivity : 0 < 2*w*δ)).mp
    (show (w-1)/(2*w*δ) ≤ w^k-1 by linarith)
  apply le_of_mul_le_mul_right _ hp
  have h2 : growth q k * (w-1) = w*(w^k-1) := growth_eq q k
  change 1*(w-1) ≤ 2*δ*growth q k*(w-1)
  linarith only [h1,congrArg (fun t => δ*t) h2]

theorem high_upper (hq : 2 < q) (hc : 1 ≤ C) (hd : 0 < δ) :
    Feasible q C δ (2*exp 3*C^highDepth q δ) :=
  feasible_upper hq.le hc hd (highDepth_ok hq hd).1 (highDepth_ok hq hd).2

lemma liftCost_sqrt : liftCost = sqrt (exp 1) := by
  rw [liftCost,Real.sqrt_eq_rpow,← Real.exp_mul,one_mul]

end SharpMetricCotype.Price
