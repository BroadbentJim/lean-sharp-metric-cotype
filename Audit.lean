import Statement
open SharpMetricCotype
#print HasCotype
#print Upper
#print Enflo.cubeLp
#print Enflo.familyLp
#print Enflo.rademacherSum
#print short
#print long
#print axis
#print step
#check upper
#check upper_all
#print axioms SharpMetricCotype.upper
#print axioms SharpMetricCotype.upper_all
#print axioms SharpMetricCotype.smoothing
#print axioms SharpMetricCotype.smooth_blocks
#print axioms SharpMetricCotype.build_flow
#print axioms SharpMetricCotype.masked_signed
#print axioms SharpMetricCotype.coord_error
#print axioms SharpMetricCotype.Flow.approximation
#print axioms SharpMetricCotype.Flow.improve
#print axioms SharpMetricCotype.forget_steps
#print axioms SharpMetricCotype.Admissible.larger
#print axioms SharpMetricCotype.choose_scale

#check SharpMetricCotype.theorem1
#check SharpMetricCotype.one_side
#print axioms SharpMetricCotype.theorem1
#print axioms SharpMetricCotype.one_side

/-!
## Normalisation checks

Expand each probability average as a sum divided by its cardinality.
These checks are separate from the proof of Theorem 1.
-/
open scoped BigOperators
namespace PaperCheck
variable {X : Type*} [NormedAddCommGroup X] {q C : ℝ} {n m : ℕ} [NeZero m]

theorem cotype_iff :
    HasCotype X q C ↔
      ∀ (r : ℕ) (v : Fin r → X),
        (∑ j, ‖v j‖ ^ q) ^ (1 / q) ≤
        C * ((∑ σ : Fin r → Bool, ‖∑ j, if σ j then v j else -v j‖ ^ q)
          / (2 : ℝ) ^ r) ^ (1 / q) := by
  rfl

theorem short_eq (f : (Fin n → ZMod m) → X) :
    short q f =
      (∑ ε : Fin n → Bool, ∑ x : Fin n → ZMod m,
        ‖f (x + (fun j => if ε j then 1 else -1)) - f x‖ ^ q)
        / ((2 : ℝ) ^ n * (m : ℝ) ^ n) := by
  simp only [short, cost, Enflo.Cube, Torus, Finset.expect_eq_sum_div_card,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    ZMod.card, Nat.cast_pow, Nat.cast_ofNat, ← Finset.sum_div]
  rw [div_div, mul_comm ((m : ℝ) ^ n)]
  rfl

theorem long_eq (f : (Fin n → ZMod m) → X) :
    long q f =
      (∑ j : Fin n, ∑ x : Fin n → ZMod m,
        ‖f (x + Pi.single j ((m / 2 : ℕ) : ZMod m)) - f x‖ ^ q)
        / (m : ℝ) ^ n := by
  simp only [long, cost, axis, Torus, Finset.expect_eq_sum_div_card,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    Nat.cast_pow, ← Finset.sum_div]

end PaperCheck

#check SharpMetricCotype.theorem2
#check SharpMetricCotype.theorem2_real
#print axioms SharpMetricCotype.Lower.one_radius
#print axioms SharpMetricCotype.Lower.integrated
#print axioms SharpMetricCotype.Lower.W_cotype
#print axioms SharpMetricCotype.Lower.universal
#print axioms SharpMetricCotype.theorem2
#print axioms SharpMetricCotype.theorem2_real
