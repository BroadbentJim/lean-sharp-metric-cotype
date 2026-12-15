import SharpMetricCotype.Endpoint.Threshold

/-! A finite observation channel for any finite set of integer points.
All distances in this file are measured in lattice units. -/
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

namespace Lattice
open Observation
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    {k : ℕ} (hk : 0 < k) (p : S → I → ℤ)

def realPoint (x : I → ℤ) : I → ℝ := fun i => x i

def frame (k : ℕ) (p : S → I → ℤ) : Finset ℤ :=
  (univ : Finset (S × I)).biUnion (fun a => Tent.sites k (p a.1 a.2))

omit [DecidableEq I] in
lemma contains (k : ℕ) (p : S → I → ℤ) (a : S × I) :
    Tent.sites k (p a.1 a.2) ⊆ frame k p :=
  fun _ h => mem_biUnion.mpr ⟨a,mem_univ _,h⟩

abbrev Sample (k : ℕ) (p : S → I → ℤ) := I → ↥(frame k p)

def visible (k : ℕ) (p : S → I → ℤ) (w : Sample k p) : I → ℤ := fun i => w i

def coord (hk : 0 < k) (p : S → I → ℤ) : Observation (S × I) (frame k p) :=
  Tent.law (p := fun a : S × I => p a.1 a.2) hk (contains k p)

def kernel (hk : 0 < k) (p : S → I → ℤ) : Observation S (Sample k p) where
  root x := ((coord hk p).tensor I).root (fun i => (x,i))
  pos x := ((coord hk p).tensor I).pos (fun i => (x,i))
  unit x := ((coord hk p).tensor I).unit (fun i => (x,i))

theorem kernel_cov : Covariance (kernel hk p) (fun x => realPoint (p x))
    (fun w => realPoint (visible k p w)) (2*(k:ℝ)) := by
  intro x v
  let b := fun a : S × I => p a.1 a.2
  exact tensor_covariance (coord hk p) (fun a => (b a:ℝ)) (fun w => (w.val:ℝ))
    (Tent.centered (p := b) hk (contains k p)) (Tent.moment (p := b) hk (contains k p))
    (fun i : I => (x,i)) v

theorem kernel_dist (x y : S) :
    size ((kernel hk p).root x - (kernel hk p).root y)^2 ≤
      10/(k:ℝ)^2 * disp (realPoint (p x)) (realPoint (p y)) := by
  refine (tensor_dist (coord hk p) (fun i : I => (x,i)) (fun i => (y,i))).trans ?_
  rw [disp,mul_sum]
  exact sum_le_sum fun i _ => Tent.distance (p := fun a : S × I => p a.1 a.2) hk
    (contains k p) (x,i) (y,i)

theorem kernel_support (x : S) (w : Sample k p) (h : (kernel hk p).root x w ≠ 0)
    (i : I) : dist (visible k p w i) (p x i) ≤ 2*k := by
  have hi : (w i).val ∈ Tent.sites k (p x i) := by
    by_contra he
    apply h
    change ∏ j, (coord hk p).root (x,j) (w j) = 0
    exact prod_eq_zero (mem_univ i) (by simp [coord,Tent.law,Tent.outside he])
  simp only [Tent.sites,mem_Icc] at hi
  rw [Int.dist_eq']
  exact_mod_cast (show |visible k p w i - p x i| ≤ 2*(k:ℤ) by rw [abs_le]; unfold visible; omega)

end Lattice

end SharpMetricCotype.Endpoint
