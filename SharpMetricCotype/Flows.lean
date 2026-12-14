module

public import SharpMetricCotype.Masked
public import SharpMetricCotype.Maximal

@[expose] public section
noncomputable section
namespace SharpMetricCotype
open MeasureTheory ProbabilityTheory Finset Enflo
open scoped ENNReal BigOperators
universe u
variable {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {k n m : ℕ} {h K A q : ℝ}

structure Flow (k : ℕ) (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  tr : Lat k → Y →L[ℝ] Y
  zero : ∀ x, tr 0 x = x
  add : ∀ a b x, tr a (tr b x) = tr (a+b) x
  iso : ∀ a x, ‖tr a x‖ = ‖x‖

namespace Flow
variable (T : Flow k Y)

def path (x : Y) (a : Lat k) := T.tr a x

def hull (x : Y) (i : Fin k) (y : Y) : Prop :=
  ∀ {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (L : Y →L[ℝ] Z) (B : ℝ), (∀ a : Lat k, a i = 0 → ‖L (T.tr a x)‖ ≤ B) → ‖L y‖ ≤ B

def omitAt (i : Fin k) (a : Lat k) := Function.update a i 0

def avg (h : ℝ) (φ : Lat k → Lat k) : Y →L[ℝ] Y :=
  ∫ z, T.tr (φ (box h z)) ∂law k

omit [CompleteSpace Y] in
theorem opint (h : ℝ) (φ : Lat k → Lat k) :
    Integrable (fun z => T.tr (φ (box h z))) (law k) := by
  apply box_int (G := fun a => T.tr (φ a)) (A := 1)
  intro a
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [T.iso,one_mul]

omit [CompleteSpace Y] in
theorem avg_apply (h : ℝ) (φ : Lat k → Lat k) (x : Y) :
    T.avg h φ x = ∫ z, T.tr (φ (box h z)) x ∂law k :=
  ContinuousLinearMap.integral_apply (T.opint h φ) x

omit [CompleteSpace Y] in
theorem avg_int (h : ℝ) (φ : Lat k → Lat k) (x : Y) :
    Integrable (fun z => T.tr (φ (box h z)) x) (law k) :=
  box_int (G := fun a => T.tr (φ a) x) (A := ‖x‖) (fun _ => (T.iso _ _).le) h

theorem commute (h : ℝ) (φ : Lat k → Lat k) (a : Lat k) (x : Y) :
    T.avg h φ (T.tr a x) = T.tr a (T.avg h φ x) := by
  rw [avg_apply, avg_apply, ← (T.tr a).integral_comp_comm (T.avg_int h φ x)]
  simp_rw [T.add, add_comm a]

theorem stay (h : ℝ) {i : Fin k} {x y : Y} (hy : T.hull x i y) :
    T.hull x i (T.avg h (omitAt i) y) := by
  intro Z _ _ _ L B hB
  rw [avg_apply, ← L.integral_comp_comm (T.avg_int h (omitAt i) y)]
  have hv (z : Vec k) : ‖L (T.tr (omitAt i (box h z)) y)‖ ≤ B := by
    apply hy (L.comp (T.tr _)) B
    intro a ha
    rw [ContinuousLinearMap.comp_apply, T.add]
    exact hB _ (by simp [omitAt,ha])
  simpa using norm_integral_le_of_norm_le (integrable_const (μ := law k) B)
    (Filter.Eventually.of_forall hv)

theorem transfer {i : Fin k} {x y : Y} (hy : T.hull x i y) (L : Y →L[ℝ] Y)
    (hc : ∀ a, L (T.tr a x) = T.tr a (L x)) : ‖L y‖ ≤ ‖L x‖ :=
  hy L _ (fun a _ => by rw [hc, T.iso])

omit [CompleteSpace Y] in
theorem walk_nat (x : Y) (i : Fin k) (a : ℕ) :
    ‖T.tr (spike i a) x - x‖ ≤ a * ‖T.tr (spike i 1) x - x‖ := by
  induction a with
  | zero =>
    rw [Nat.cast_zero, show spike i 0 = 0 by ext; simp [spike], T.zero]
    simp
  | succ a ih =>
    have he : spike i (↑(a+1 : ℕ)) = spike i a + spike i 1 := by
      ext j; by_cases hh : j = i <;> simp [spike,hh]
    rw [he, ← T.add]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (T.tr (spike i a) x) _).trans ?_
    rw [← map_sub,T.iso,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact add_le_add_left ih _

omit [CompleteSpace Y] in
theorem walk (x : Y) (i : Fin k) (a : ℤ) :
    ‖T.tr (spike i a) x - x‖ ≤ |(a:ℝ)| * ‖T.tr (spike i 1) x - x‖ := by
  by_cases ha : 0 ≤ a
  · have ht := T.walk_nat x i a.natAbs
    rw [show (a.natAbs:ℤ) = a by omega] at ht
    simpa using ht
  have ht := T.walk_nat x i a.natAbs
  rw [← T.iso (spike i (a.natAbs:ℤ)),map_sub,T.add,show spike i (a.natAbs:ℤ) + spike i a = 0 by
    ext j; by_cases hj : j = i <;> simp [spike,hj,abs_of_neg (lt_of_not_ge ha)],T.zero,norm_sub_rev]
  simpa using ht

end Flow
end SharpMetricCotype
