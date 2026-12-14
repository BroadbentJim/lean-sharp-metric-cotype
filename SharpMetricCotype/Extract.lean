module

public import SharpMetricCotype.Exchange

@[expose] public section
noncomputable section
namespace SharpMetricCotype
open MeasureTheory ProbabilityTheory Finset Enflo
open scoped ENNReal BigOperators
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {k n m d s : ℕ} {q C : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]

variable [NeZero m]

def forget (y : Samples q n m X) (x : Torus n m) := avgX (fun ε => y (ε,x))

omit [Fact (1 ≤ ENNReal.ofReal q)] in
theorem forget_err (hq : 1 ≤ q) (f : Torus n m → X) (y : Samples q n m X) :
    err q f (forget y) ≤ ‖y - basePoint q f‖^q / (Fintype.card (Sample n m) : ℝ) := by
  rw [← sample_moment hq, ← univ_product_univ, expect_product,expect_comm]
  apply expect_le_expect
  intro x _
  rw [norm_sub_rev]
  have he : forget y x - f x = avgX (fun ε => y (ε,x) - f x) := by
    rw [← avgX_sub,avgX_const]
    rfl
  rw [he]
  exact avgX_bound hq _

variable [NeZero s] [CompleteSpace X]
theorem forget_steps (hq : 1 ≤ q) (he : 2 ∣ s) (i : Fin k)
    (f : Torus (k*d) (m*s) → X) {y : Samples q (k*d) (m*s) X}
    (hy : (sampleFlow k d (m*s) hq).hull (basePoint q f) i y) :
    (𝔼 η : Cube d, cost q (forget y) (block m s i d (step m η))) ≤
      ‖(sampleFlow k d (m*s) hq).tr (spike i (↑(s/2 : ℕ))) y - y‖^q /
        (Fintype.card (Sample (k*d) (m*s)) : ℝ) := by
  let V := (sampleFlow k d (m*s) hq).tr (spike i (↑(s/2 : ℕ))) y - y
  let W := fun (ε : Cube (k*d)) (η : Cube d) => 𝔼 x,
    ‖y (ε,x + block m s i d (step m η)) - y (ε,x)‖^q
  have ha (ε : Cube (k*d)) (η : Cube d) :
      W (patchBlock i ε η) (restrictBlock i d ε) = 𝔼 x, ‖V (ε,x)‖^q := by
    unfold W
    apply expect_congr rfl
    intro x _
    simp_rw [independent_block hq f hy]
    change _ = ‖y (ε, x + displacement (m*s) (liftLat d (spike i (↑(s/2 : ℕ)))) ε) - y (ε,x)‖^q
    rw [stride_disp i he]
  have hw : (𝔼 ε, 𝔼 η, W ε η) = 𝔼 w, ‖V w‖^q := by
    have hh := Fintype.expect_equiv (exchange i d)
      (fun w => 𝔼 x, ‖V (w.1,x)‖^q) (fun w => W w.1 w.2)
      (fun w => (ha w.1 w.2).symm)
    rw [← univ_product_univ,expect_product,expect_product] at hh
    simp only [Fintype.expect_const] at hh
    rw [← univ_product_univ,expect_product,hh]
  rw [← sample_moment hq, ← hw,expect_comm]
  apply expect_le_expect
  intro η _
  unfold W
  rw [expect_comm]
  apply expect_le_expect
  intro x _
  unfold forget
  rw [avgX_sub]
  exact avgX_bound hq _

end SharpMetricCotype
