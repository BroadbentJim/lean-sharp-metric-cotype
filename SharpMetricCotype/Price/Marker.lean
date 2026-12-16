import SharpMetricCotype.Basic
import Mathlib.Data.Fintype.Perm

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

/- A marked order gives a common random set for every discrete derivative.
    This lemma has no reference to a metric, smooth extension or mesh. -/
namespace Marker
variable {k : ℕ}

abbrev Order (k : ℕ) := Option (Fin k) ≃ Fin (k+1)

def initial (e : Order k) (t : ℕ) : Finset (Fin k) :=
  univ.filter fun j => (e (some j)).val < t

def beforeMark (e : Order k) := initial e (e none).val

def swapMark (i : Fin k) : Equiv.Perm (Order k) where
  toFun e := (Equiv.swap (some i) none).trans e
  invFun e := (Equiv.swap (some i) none).trans e
  left_inv e := by ext j; simp
  right_inv e := by ext j; simp

def changeAt (H : Finset (Fin k) → ℝ) (s : Finset (Fin k)) (i : Fin k) :=
  H (insert i s) - H (s.erase i)

lemma step (H : Finset (Fin k) → ℝ) (e : Order k) (i : Fin k) :
    H (initial e ((e (some i)).val+1)) - H (initial e (e (some i)).val) =
      changeAt H (beforeMark (swapMark i e)) i := by
  have he (j : Fin k) (hj : j ≠ i) :
      j ∈ beforeMark (swapMark i e) ↔ (e (some j)).val < (e (some i)).val := by
    simp [beforeMark, initial, swapMark, Equiv.swap_apply_def, hj]
  have h₁ : initial e ((e (some i)).val+1) = insert i (beforeMark (swapMark i e)) := by
    ext j
    by_cases hj : j = i
    · subst j; simp [initial]
    have hn : (e (some j)).val ≠ (e (some i)).val :=
      fun h => hj (Option.some.inj (e.injective (Fin.ext h)))
    rw [mem_insert, he j hj]
    simp only [initial,mem_filter,mem_univ,true_and]
    omega
  have h₂ : initial e (e (some i)).val = (beforeMark (swapMark i e)).erase i := by
    ext j
    by_cases hj : j = i
    · subst j; simp [initial]
    rw [mem_erase, he j hj]
    simp [initial,hj]
  rw [h₁,h₂,changeAt]

lemma telescope (H : Finset (Fin k) → ℝ) (e : Order k) :
    (∑ i, changeAt H (beforeMark (swapMark i e)) i) = H univ - H ∅ := by
  let d (t : ℕ) := H (initial e (t+1)) - H (initial e t)
  have h0 : initial e 0 = ∅ := by ext j; simp [initial]
  have hk : initial e (k+1) = univ := by
    ext j
    simp only [initial,mem_filter,mem_univ,true_and,iff_true]
    exact (e (some j)).isLt
  have hn : initial e ((e none).val+1) = initial e (e none).val := by
    ext j
    have h : (e (some j)).val ≠ (e none).val := by
      intro h
      cases e.injective (Fin.ext h)
    simp only [initial,mem_filter,mem_univ,true_and]
    omega
  have hd : d (e none).val = 0 := by simp [d,hn]
  have h := e.sum_comp (fun t : Fin (k+1) => d t.val)
  rw [Fintype.sum_option,hd,zero_add,Fin.sum_univ_eq_sum_range d] at h
  simp_rw [← step H e]
  refine h.trans ?_
  simpa only [hk,h0] using sum_range_sub (fun t => H (initial e t)) (k+1)

theorem marked_order (H : Finset (Fin k) → ℝ) :
    (𝔼 e : Order k, ∑ i, changeAt H (beforeMark e) i) = H univ - H ∅ := by
  let _ : Nonempty (Order k) := ⟨Fintype.equivFinOfCardEq (by simp)⟩
  have h (i : Fin k) : (𝔼 e : Order k, changeAt H (beforeMark (swapMark i e)) i) =
      𝔼 e : Order k, changeAt H (beforeMark e) i :=
    Fintype.expect_equiv (swapMark i) _ _ (fun _ => rfl)
  rw [expect_sum_comm]
  simp_rw [← h]
  rw [← expect_sum_comm]
  simp_rw [telescope H, Fintype.expect_const]


end Marker

end SharpMetricCotype.Price
