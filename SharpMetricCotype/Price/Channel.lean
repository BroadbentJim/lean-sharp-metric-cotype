import SharpMetricCotype.Price.Noise
import SharpMetricCotype.Book.Average

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open MeasureTheory Book
namespace Noise.Channel

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω] {A L τ : ℝ}

def avg (R : Channel A) (I : Type) [Fintype I] :=
  Average.ofLaw (Measure.pi fun _ : I => R.ν)

def sample (R : Channel A) (x : I → ℝ) (z : I → R.Z) := fun i => R.draw (x i) (z i)

omit [Fintype I] in
lemma meas_sample (R : Channel A) (x : I → ℝ) : Measurable (R.sample x) :=
  Measurable.of_eval fun i => (R.measurable (x i)).comp (measurable_pi_apply i)

def mean (R : Channel A) (x : I → ℝ) (P : (I → R.Z) → ℝ) :=
  (R.avg I).av (fun z => P (R.sample x z))

variable {R : Channel A} {P : (I → R.Z) → ℝ}

lemma mean_eq (hm : Measurable P) (hp : ∀ z, |P z| ≤ 1) (x : I → ℝ) :
    R.mean x P = ∫ z, P (R.sample x z) ∂(Measure.pi fun _ : I => R.ν) :=
  (R.avg I).eq (Ranks.bounded _ (hm.comp (R.meas_sample x)) (fun _ => hp _))

lemma mean_bound {b : ℝ} (hm : Measurable P) (hp : ∀ z, |P z| ≤ b) (x : I → ℝ) :
    |R.mean x P| ≤ b := (R.avg I).bound (hm.comp (R.meas_sample x)) (fun _ => hp _)

lemma mean_meas {F : Ω → (I → R.Z) → ℝ} (hm : Measurable (Function.uncurry F))
    (hp : ∀ y z, |F y z| ≤ 1) (x : I → ℝ) :
    Measurable (fun y => R.mean x (F y)) := by
  have h (y) : Measurable (F y) := hm.comp (measurable_const.prodMk measurable_id)
  simp_rw [mean_eq (h _) (hp _)]
  exact (show Measurable (Function.uncurry fun y z => F y (R.sample x z)) from
    hm.comp (measurable_fst.prodMk ((R.meas_sample x).comp measurable_snd))).stronglyMeasurable.integral_prod_right.measurable

theorem translate (hm : Measurable P) (hp : ∀ z, |P z| ≤ 1)
    {x y : I → ℝ} {D : ℝ} (hd : 0 ≤ D) (hs : ∑ i, (A*|y i-x i|)^2 ≤ D^2) :
    |R.mean y P - R.mean x P| ≤ D := by
  rw [mean_eq hm hp,mean_eq hm hp]
  exact variation (product (fun i => R.shift (x i) (y i)) hs) hd (R.meas_sample x) P hm hp

def Lip (R : Channel A) (u : ℝ) (P : (I → R.Z) → ℝ) :=
  ∀ z w : I → R.Z, ∀ d : ℝ, 0 ≤ d → (∀ i, R.d (z i) (w i) ≤ d) → |P z - P w| ≤ u*d

theorem couple (hm : Measurable P) {u : ℝ} (hl : R.Lip u P) (ha : 0 ≤ A)
    {x y : I → ℝ} {D : ℝ} (hd : 0 ≤ D) (hs : ∀ i, |y i-x i| ≤ D) :
    |R.mean x P - R.mean y P| ≤ u*(A*D) := by
  unfold mean
  rw [← Average.sub]
  refine (R.avg I).bound ((hm.comp (R.meas_sample x)).sub (hm.comp (R.meas_sample y))) ?_
  exact fun z => hl _ _ _ (mul_nonneg ha hd) fun i =>
    (R.lip _ _ _).trans (mul_le_mul_of_nonneg_left (hs i) ha)

def project (R : Channel A) (c : I → Bool) (z : I → Bool → R.Z) : I → R.Z :=
  fun i => z i (c i)

lemma meas_project (R : Channel A) (c : I → Bool) : Measurable (R.project c) :=
  (selectLaw R.ν c).measurable

theorem selected (ha : 0 ≤ A) (hl : 2 < L) (ht : 0 < τ)
    (hm : Measurable P) (hp : ∀ z, |P z| ≤ 1) (x : I → ℝ) (c : I → Bool) :
    (double R ha hl ht).mean x (fun z => P (R.project c z)) =
    R.mean (fun i => Grids.raw (Grids.factor L*τ) L τ (c i) (x i)) P := by
  let y := fun i => Grids.raw (Grids.factor L*τ) L τ (c i) (x i)
  have hm' : Measurable (fun z => P (R.project c z)) := hm.comp (R.meas_project c)
  rw [mean_eq (R:=double R ha hl ht) hm' (fun _ => hp _),mean_eq (R:=R) hm hp]
  have h := selectLaw R.ν c
  exact (integral_map h.measurable.aemeasurable
    (hm.comp (R.meas_sample y)).aestronglyMeasurable).symm.trans (by rw [h.map_eq];rfl)

omit [Fintype I] in
theorem lip_project (ha : 0 ≤ A) (hl : 2 < L) (ht : 0 < τ) {u : ℝ}
    (h : R.Lip u P) (c : I → Bool) :
    (double R ha hl ht).Lip u (fun z => P (R.project c z)) := by
  intro z w d hd hzw
  apply h _ _ d hd
  intro i
  exact (single_le_sum (f:=fun b => R.d (z i b) (w i b))
    (fun b _ => R.nn _ _) (mem_univ (c i))).trans (hzw i)

end Noise.Channel

end SharpMetricCotype.Price
