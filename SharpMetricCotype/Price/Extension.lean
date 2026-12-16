import SharpMetricCotype.Price.Vertices
import SharpMetricCotype.Masked

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

namespace Face
variable {a p k : ℕ} [NeZero a] {K : ℝ}

/-- The McShane minimum needs only the finite support of the draw. -/
theorem extend (a p : ℕ) [NeZero a] (hK : 0 ≤ K) (f : Grid k → ℝ)
    (hf : LipLat f K) :
    ∃ g : Grid k → ℝ, (∀ z w, (∀ i, |z i - w i| ≤ (1:ℤ)) → |g z - g w| ≤ K/2) ∧
      ∀ (d : Draws a p k) z, (∀ i, |z i - 2*lattice d i| ≤ (1:ℤ)) →
        |f (lattice d) - g z| ≤ K/2 := by
  let R (z : Grid k) : Fin k → ℝ := fun i => z i
  let D (x : Grid k) : Grid k := fun i => 2*x i
  let F (z : Grid k) (d : Draws a p k) :=
    f (lattice d) + K/2 * dist (R z) (R (D (lattice d)))
  have hex (z : Grid k) : ∃ d, ∀ u, F z d ≤ F z u := by
    obtain ⟨d,_,hd⟩ := exists_min_image univ (F z) univ_nonempty
    exact ⟨d,fun u => hd u (mem_univ _)⟩
  choose m hm using hex
  let g z := F z (m z)
  have hle (z w : Grid k) (h : ∀ i, |z i - w i| ≤ (1:ℤ)) : g z - g w ≤ K/2 := by
    have hw : dist (R z) (R w) ≤ 1 := by
      rw [dist_pi_le_iff zero_le_one]
      intro i
      rw [Real.dist_eq]
      dsimp [R]
      exact_mod_cast h i
    have hd := dist_triangle (R z) (R w) (R (D (lattice (m w))))
    refine sub_le_iff_le_add.mpr ((hm z (m w)).trans ?_)
    dsimp only [g,F]
    nlinarith [mul_le_mul_of_nonneg_left (hd.trans (add_le_add_left hw _)) hK]

  have hl (z w : Grid k) (h : ∀ i, |z i - w i| ≤ (1:ℤ)) : |g z - g w| ≤ K/2 :=
    abs_sub_le_iff.mpr ⟨hle z w h,hle w z fun i => (abs_sub_comm _ _).trans_le (h i)⟩
  refine ⟨g,hl,?_⟩
  intro d z hz
  let x := lattice d
  have he : g (D x) = f x := by
    refine le_antisymm ((hm (D x) d).trans ?_) ?_
    · simp [F,x]
    let y := lattice (m (D x))
    let r := dist (R (D x)) (R (D y))
    have hb (i : Fin k) : |(x i:ℝ) - y i| ≤ r/2 := by
      have hi := (dist_pi_le_iff (show 0 ≤ r from dist_nonneg)).mp
        (show dist (R (D x)) (R (D y)) ≤ r from le_rfl) i
      simp only [Real.dist_eq,R,D,Int.cast_mul,Int.cast_ofNat,abs_le] at hi
      rw [abs_le]; constructor <;> linarith
    have ht := hf x y (r/2) (div_nonneg dist_nonneg (by norm_num)) hb
    rw [Real.norm_eq_abs] at ht
    change f x ≤ f y + K/2*r
    linarith [(le_abs_self _).trans ht]
  rw [← show g (D (lattice d)) = f (lattice d) from he, abs_sub_comm]
  exact hl z _ hz

end Face

end SharpMetricCotype.Price
