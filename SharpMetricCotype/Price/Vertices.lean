import SharpMetricCotype.Price.Pairing
import SharpMetricCotype.Price.Marker

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

namespace Face
open Marker
variable {a p k : ℕ}

abbrev Grid (k : ℕ) := Fin k → ℤ

def vertex (σ : Cube k) (s : Finset (Fin k)) (d : Draws a p k) : Grid k :=
  fun i => edge (if i ∈ s then σ i else !(σ i)) (d i)

def lattice (d : Draws a p k) : Grid k := fun i => point (d i)

def signed (σ : Cube k) (f : Grid k → ℝ) (r : ℤ) (z : Grid k) : ℝ :=
  ∑ i, sign (σ i) * (f (Function.update z i r) - f (Function.update z i (-r)))

variable [NeZero a]

theorem lattice_pair (σ : Cube k) (f : Grid k → ℝ) :
    (𝔼 d : Draws a p k, score σ d * f (lattice d)) =
      𝔼 d : Draws a p k, signed σ f a (lattice d) := by
  refine pairing σ (fun d => f (lattice d))
    (fun d i b => f (Function.update (lattice d) i (if b then (a:ℤ) else -a))) ?_
  intro d i j b
  congr 1
  funext l
  by_cases hl : l = i
  · subst l; simp [lattice,point]
  · simp [lattice,hl]

theorem vertex_pair (σ : Cube k) (s : Finset (Fin k)) (g : Grid k → ℝ) :
    (𝔼 d : Draws a p k, score σ d * g (vertex σ s d)) =
      𝔼 d : Draws a p k, signed σ g (2*a) (vertex σ s d) := by
  refine pairing σ (fun d => g (vertex σ s d))
    (fun d i b => g (Function.update (vertex σ s d) i (if b then 2*(a:ℤ) else -(2*a)))) ?_
  intro d i j b
  congr 1
  funext l
  by_cases hl : l = i
  · subst l; simp [vertex,edge]
  · simp [vertex,hl]

lemma increments (σ : Cube k) (s : Finset (Fin k)) (g : Grid k → ℝ) :
    (𝔼 d : Draws a p k, ∑ i, changeAt (fun t => g (vertex σ t d)) s i) =
    (p:ℝ)/(4*a*(p+1)) * 𝔼 d : Draws a p k, score σ d * g (vertex σ s d) := by
  rw [vertex_pair]
  unfold signed
  rw [expect_sum_comm,expect_sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [replace_draw i (fun d : Draws a p k => changeAt (fun t => g (vertex σ t d)) s i),
    mul_expect]
  refine expect_congr rfl fun d _ => ?_
  have h₁ (u : Draw a p) : vertex σ (insert i s) (Function.update d i u) =
      Function.update (vertex σ s d) i (edge (σ i) u) := by
    funext l
    by_cases hl : l = i
    · subst l; simp [vertex]
    · simp [vertex,hl]
  have h₂ (u : Draw a p) : vertex σ (s.erase i) (Function.update d i u) =
      Function.update (vertex σ s d) i (edge (!(σ i)) u) := by
    funext l
    by_cases hl : l = i
    · subst l; simp [vertex]
    · simp [vertex,hl]
  simp only [changeAt,h₁,h₂]
  rw [← mul_assoc]
  exact edge_mean (σ i) (fun z => g (Function.update (vertex σ s d) i z))

theorem interval_identity (σ : Cube k) (g : Grid k → ℝ) :
    (p:ℝ)/(4*a*(p+1)) * (𝔼 e : Order k, 𝔼 d : Draws a p k,
      score σ d * g (vertex σ (beforeMark e) d)) =
    𝔼 d : Draws a p k, (g (vertex σ univ d) - g (vertex σ ∅ d)) := by
  rw [mul_expect]
  simp_rw [← increments]
  rw [expect_comm]
  exact expect_congr rfl fun d _ => marked_order (fun s => g (vertex σ s d))

end Face

end SharpMetricCotype.Price
