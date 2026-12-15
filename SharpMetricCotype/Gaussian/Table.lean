import SharpMetricCotype.Gaussian.Cubature
import SharpMetricCotype.Gaussian.Tilt
import SharpMetricCotype.Endpoint.Covariance
noncomputable section
open Finset Real MeasureTheory
open scoped BigOperators Topology
namespace SharpMetricCotype.Gaussian.Square
open Endpoint Endpoint.Observation
variable {I S Ω : Type} [Fintype I] [Fintype S] [Nonempty S] [Fintype Ω]
    {r R η : ℝ} {X : S → I → ℝ}

/- Every probe is a translate x + (z - y)/2. Taking z=y gives x
and taking y=x gives the midpoint of x and z. -/
abbrev Probe (S : Type) := S × S × S
def atom (x : S) : Probe S := (x,x,x)
def probe (X : S → I → ℝ) (u : Probe S) (i : I) :=
  X u.1 i + (X u.2.2 i - X u.2.1 i)/2
def logDensity (r : ℝ) (w x : I → ℝ) := ∑ i, ratio r (x i) (w i)
def overlap (r : ℝ) (x y : I → ℝ) := exp (-disp x y / (8*r^2))
def factor (r : ℝ) (x y z : I → ℝ) :=
  exp ((2*disp x y - 2*disp x z + disp y z)/(8*r^2))

structure Row (r : ℝ) (X : S → I → ℝ) (p : Probe S → ℝ) : Prop where
  pos : ∀ u, 0 ≤ p u
  affinity : ∀ x y, p (atom x)*p (atom y) =
    (overlap r (X x) (X y)*p (x,x,y))^2
  compare : ∀ x y z, p (atom x)^2*p (atom z) =
    (factor r (X x) (X y) (X z)*p (x,y,z))^2*p (atom y)

omit [Fintype S] [Nonempty S] in
lemma row (r : ℝ) (X : S → I → ℝ) (w : I → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Row r X (t • fun u => exp (logDensity r w (probe X u))) := by
  have hd (x) : probe X (atom x) = X x := by ext;simp [probe,atom]
  refine ⟨fun _ => mul_nonneg ht (exp_pos _).le,?_,?_⟩
  · intro x y
    have h : logDensity r w (X x)+logDensity r w (X y) =
        2*(-disp (X x) (X y)/(8*r^2)+logDensity r w (probe X (x,x,y))) := by
      simp only [logDensity,disp,← sum_add_distrib,← sum_neg_distrib,sum_div,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [ratio,probe];ring
    simp only [Pi.smul_apply,smul_eq_mul,hd,overlap]
    rw [mul_mul_mul_comm,← exp_add,h,two_mul,exp_add,exp_add]
    ring
  intro x y z
  let c := (2*disp (X x) (X y)-2*disp (X x) (X z)+disp (X y) (X z))/(8*r^2)
  have h : 2*logDensity r w (X x)+logDensity r w (X z) =
      2*(c+logDensity r w (probe X (x,y,z)))+logDensity r w (X y) := by
    simp only [c,logDensity,disp,mul_sum,← sum_sub_distrib,← sum_add_distrib,sum_div]
    refine sum_congr rfl fun i _ => ?_
    simp only [ratio,probe];ring
  simp only [Pi.smul_apply,smul_eq_mul,hd]
  have he := congrArg exp h
  simp only [two_mul,exp_add] at he
  unfold factor
  unfold c at he
  linear_combination t^3*he

theorem table (hr : 0 < r) (X : S → I → ℝ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → Probe S → ℝ),
      (∀ u, ∑ w, p w u = 1) ∧ ∀ w, Row r X (p w) := by
  let f := fun w u => exp (logDensity r w (probe X u))
  have h (u) : Tilt (block I r) (fun w => w + probe X u)
      (fun w => logDensity r w (probe X u)) :=
    Tilt.product (fun _ : I => normal r) (fun i x => x + probe X u i)
      (fun i => ratio r (probe X u i)) fun i => tilt_real hr _
  obtain ⟨Ω,hΩ,p,hs,hp⟩ := cubature (μ := block I r) f (fun u => (h u).meas.exp)
    (fun _ _ => exp_pos _) (fun u => (h u).finite) (fun u => (h u).unit)
  refine ⟨Ω,hΩ,p,hs,fun w => ?_⟩
  have hh {P : (Probe S → ℝ) → Prop} (hc : IsClosed {a | P a})
      (he : ∀ a, Row r X a → P a) : P (p w) := by
    refine (closure_minimal (t := {a | P a}) ?_ hc) (hp w)
    rintro _ ⟨y,t,ht,rfl⟩
    exact he _ (row _ _ _ ht)
  exact ⟨fun u => hh (isClosed_le continuous_const (continuous_apply u)) (fun _ a => a.pos u),
    fun x y => hh (isClosed_eq (by fun_prop) (by fun_prop)) (fun _ a => a.affinity x y),
    fun x y z => hh (isClosed_eq (by fun_prop) (by fun_prop)) (fun _ a => a.compare x y z)⟩

end SharpMetricCotype.Gaussian.Square
