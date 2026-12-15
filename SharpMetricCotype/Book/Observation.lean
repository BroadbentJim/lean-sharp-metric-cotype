import SharpMetricCotype.Book.Schedule
noncomputable section
open Finset Enflo Real MeasureTheory
open scoped BigOperators
namespace SharpMetricCotype.Book
open Endpoint Lower Gaussian
open Endpoint.Square Endpoint.Lattice Endpoint.Observation
variable {n b K : ℕ} [NeZero (4*b)]
namespace Schedule
variable (S : Schedule n b K) {C : Finset (Position n b)}

lemma oscillation (hc : (C.card:ℝ) ≤ (n:ℝ)^2) (hn : C.Nonempty)
    (x : Position n b) (v : Directions n) (I : Finset (Fin K)) {u : ℝ} (hu : u ≤ 2) :
    S.L^2*(∫ y, ⨆ c : C, |S.signal u c.val x (push x v I y) -
      S.signal u c.val (next x v) y| ∂S.μ) ≤ 12*S.model.toll S.η I := by
  have he (c : Position n b) : offset (next x v) c = offset x c + offset (next x v) x := by
    rw [← gap c x v];abel
  have H := S.setup.estimate S.p I (offset x) _ (S.step x v).1 (S.step x v).2 hu C hn hc
  simp_rw [← he] at H
  exact H

def weight (C : Finset (Position n b)) (x : Position n b) (y : Air n K) (c : Position n b) :=
  (S.signal 2 c x y)^S.L / Powers.den S.L (fun z : C => S.signal 2 z.val x y)

omit [NeZero (4*b)] in
lemma hm (C : Finset (Position n b)) (x c : Position n b) :
    Measurable (fun y => S.weight C x y c) := by
  have h (c) := S.measurable 2 c x
  unfold weight Powers.den Powers.mass
  fun_prop

lemma variation (hc : (C.card:ℝ) ≤ (n:ℝ)^2)
    (x : Position n b) (v : Directions n) (I : Finset (Fin K)) :
    S.avg.av (fun y => ∑ c ∈ C, |S.weight C x (push x v I y) c -
      S.weight C (next x v) y c|) ≤ S.model.toll S.η I := by
  rcases C.eq_empty_or_nonempty with he|hn
  · rw [he]
    simp only [sum_empty,S.avg.const]
    exact S.model.toll_nn S.ep.le I
  let _ : Nonempty C := hn.to_subtype
  let f : Air n K → C → ℝ := fun y c => S.signal 2 c.val x (push x v I y)
  let g : Air n K → C → ℝ := fun y c => S.signal 2 c.val (next x v) y
  have hf (c : C) : Measurable (fun y => f y c) :=
    (S.measurable _ _ _).comp (shift_cont _ _).measurable
  have hg (c : C) : Measurable (fun y => g y c) := S.measurable _ _ _
  have fp (y c) : f y c ∈ Set.Icc (0:ℝ) 1 := S.range _ _ _ _
  have gp (y c) : g y c ∈ Set.Icc (0:ℝ) 1 := S.range _ _ _ _
  have hc' : (Fintype.card C:ℝ) ≤ exp (2*S.L) := by
    rw [Fintype.card_coe,two_mul,exp_add,← sq]
    exact hc.trans (pow_le_pow_left₀ (by positivity) (by linarith [S.setup.log]) _)
  simp_rw [← Finset.sum_attach C]
  change S.avg.av (fun y => ∑ i : C, |Powers.wt S.L (f y) i -
    Powers.wt S.L (g y) i|) ≤ _
  rw [S.avg.eq (Powers.variation_int S.L hf hg (fun y i => (fp y i).1) (fun y i => (gp y i).1))]
  exact Powers.choice S.setup.large hc' hf hg fp gp (S.oscillation hc hn x v I le_rfl)

end Schedule
end SharpMetricCotype.Book
