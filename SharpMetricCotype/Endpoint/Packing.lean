import SharpMetricCotype.Endpoint.Observation

/-! The packing bound only uses the off-diagonal affinities. -/
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

namespace Observation
variable {S Ω : Type} [Fintype Ω] (B : Observation S Ω)

def affinity (x y : S) := ∑ w, B.root x w * B.root y w

lemma affinity_self (x : S) : B.affinity x x = 1 := by
  simpa only [affinity,sq] using B.unit x

lemma affinity_comm (x y : S) : B.affinity x y = B.affinity y x := by
  unfold affinity; exact sum_congr rfl fun _ _ => mul_comm _ _

variable {η : ℝ} {a : Ω → ℝ}

lemma packing (ha : Envelope a) (hη : 0 < η) (P : Finset S)
    (hr : ∀ x ∈ P, η < ∑ w, B.root x w * a w)
    (hs : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → B.affinity x y ≤ η^2/2) :
    (P.card : ℝ) * η^2 ≤ 2 := by
  classical
  let v := fun w => ∑ x ∈ P, B.root x w
  have hp : (P.card : ℝ) * η ≤ size v := by
    calc
      _ = ∑ _x ∈ P, η := by simp
      _ ≤ ∑ x ∈ P, ∑ w, B.root x w * a w := sum_le_sum fun x hx => (hr x hx).le
      _ = ∑ w, v w * a w := by simp only [v,sum_mul]; rw [sum_comm]
      _ ≤ size v * size a := schwarz v a
      _ ≤ _ := mul_le_of_le_one_right (size_nn _) (size_le zero_le_one (by simpa using ha.small))
  have ht : size v ^ 2 ≤ (P.card : ℝ) * (1 + P.card * (η^2/2)) := by
    calc
      _ = ∑ x ∈ P, ∑ y ∈ P, B.affinity x y := by
        rw [size_sq]
        simp only [v,sq,sum_mul,mul_sum,affinity]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun w _ => mul_comm _ _
      _ ≤ ∑ _x ∈ P, (1 + P.card * (η^2/2)) := by
        refine sum_le_sum fun x hx => ?_
        calc
          _ ≤ ∑ y ∈ P, ((if x = y then 1 else 0) + η^2/2) := by
            apply sum_le_sum
            intro y hy
            split
            · subst y; rw [affinity_self]; exact le_add_of_nonneg_right (by positivity)
            · rw [zero_add]; exact hs _ hx _ hy ‹_›
          _ = _ := by simp [sum_add_distrib,hx]
      _ = _ := by simp; ring
  rcases P.eq_empty_or_nonempty with h|h
  · simp [h]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < P.card by exact_mod_cast card_pos.mpr h)
  nlinarith only [(pow_le_pow_left₀ (by positivity) hp 2).trans ht]

variable [Fintype S]

lemma cover (ha : Envelope a) (hη : 0 < η) :
    ∃ P : Finset S, (P.card : ℝ) * η^2 ≤ 2 ∧
       ∀ x, η < ∑ w, B.root x w * a w → ∃ y ∈ P, x = y ∨ η^2/2 < B.affinity x y := by
  classical
  let ok (P : Finset S) :=
    (∀ x ∈ P, η < ∑ w, B.root x w * a w) ∧
    ∀ x ∈ P, ∀ y ∈ P, x ≠ y → B.affinity x y ≤ η^2/2
  let D := univ.filter ok
  have h₀ : ∅ ∈ D := by simp [D,ok]
  obtain ⟨P,hP,hmax⟩ := exists_max_image D Finset.card ⟨_,h₀⟩
  have hp := (mem_filter.mp hP).2
  refine ⟨P,B.packing ha hη P hp.1 hp.2,?_⟩
  intro x hx
  by_contra! h
  have hxp : x ∉ P := fun g => (h x g).1 rfl
  have hq : insert x P ∈ D := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_,?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact hx
      · exact hp.1 _ hy
    intro y hy z hz hn
    rcases mem_insert.mp hy with rfl|hy' <;> rcases mem_insert.mp hz with rfl|hz'
    · contradiction
    · exact (h _ hz').2
    · rw [affinity_comm]; exact (h _ hy').2
    exact hp.2 y hy' z hz' hn
  have hlt := hmax _ hq
  rw [card_insert_of_notMem hxp] at hlt
  omega

end Observation

end SharpMetricCotype.Endpoint
