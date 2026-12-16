import SharpMetricCotype.Price.SharpOrbit
import SharpMetricCotype.Larger

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

variable {X : Type*} [NormedAddCommGroup X] {n m M : ℕ} [NeZero m] {q C : ℝ}

theorem tight_size (x : ZMod m) :
    (roundSize M x : ℝ) ≤ (M:ℝ)/(2*m)+1 := by
  have hv : 0 < m := NeZero.pos m
  have hl : liftIndex m M x.val ≤ liftIndex m M (x.val+1) :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
  have ha := Nat.div_add_mod (x.val*(M/2)) m
  have hb := Nat.mul_div_le ((x.val+1)*(M/2)) m
  rw [add_mul,one_mul] at hb
  have ht := Nat.mod_lt (x.val*(M/2)) hv
  have hu : roundSize M x * m ≤ M/2+m := by
    rw [roundSize,Nat.sub_mul,mul_comm _ m,mul_comm (liftIndex m M x.val) m]
    unfold liftIndex
    rw [add_mul,one_mul]
    omega
  have h : roundSize M x * (2*m) ≤ M+2*m := by
    rw [mul_left_comm]
    omega
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  rw [div_add_one (by positivity : (2:ℝ)*m ≠ 0),le_div_iff₀ (by positivity)]
  exact_mod_cast h

variable [NeZero M]
theorem tight_short (hq : 1 ≤ q) (he : 4 ∣ M) (f : Torus n M → X) :
    (𝔼 x, short q (fun z : Torus n m => f (x + rounded M z))) ≤
      (2*((M:ℝ)/(2*m)+1))^q * short q f := by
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
  have hr := sharpDisp hq f (by positivity : 0 ≤ (M:ℝ)/(2*m)+1)
    (fun i => (roundSize M (z i) : ℤ)) (fun i => by simpa using tight_size (M:=M) (z i))
  have hx (ε : Cube n) : displacement M (fun i => (roundSize M (z i) : ℤ)) ε =
      evenStep M (fun i => roundSize M (z i)) ε := by
    ext i; simp [displacement,evenStep]
  simp_rw [hx] at hr
  exact hr

theorem transfer (hq : 1 ≤ q) (hm : 4 ∣ m) (he : 4 ∣ M)
    (hC : 0 ≤ C) (h : Admissible X q n m (C^q)) :
    Admissible X q n M ((C * (1+2*m/(M:ℝ)))^q) := by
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
  refine hp.trans ((mul_le_mul_of_nonneg_left (tight_short (m:=m) hq he f)
    (by positivity : 0 ≤ C^q*(m:ℝ)^q)).trans ?_)
  have hm' : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  have hM' : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  rw [← mul_assoc,← Real.mul_rpow hC (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  exact le_of_eq (by congr 2; field_simp)

end SharpMetricCotype.Price
