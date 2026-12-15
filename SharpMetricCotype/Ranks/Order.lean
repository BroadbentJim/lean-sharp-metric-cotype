import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Layercake
noncomputable section
open Finset MeasureTheory Real
open scoped BigOperators Topology
namespace SharpMetricCotype.Ranks

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {ρ T : ℝ}

def Best (S A : Finset I) (k : ℕ) (x : I → ℝ) :=
  A ⊆ S ∧ A.card = k ∧ ∀ i ∈ A, ∀ j ∈ S, j ∉ A → x j ≤ x i

omit [Fintype I] in
lemma choose_best (S : Finset I) (hk : k ≤ S.card) (x : I → ℝ) :
    ∃ A, Best S A k x := by
  have hn : (S.powersetCard k).Nonempty := by
    rw [← card_pos,card_powersetCard]; exact Nat.choose_pos hk
  obtain ⟨A,hA,hm⟩ := exists_max_image _ (fun A => ∑ i ∈ A, x i) hn
  obtain ⟨ha,hb⟩ := mem_powersetCard.mp hA
  refine ⟨A,ha,hb,?_⟩
  intro i hi j hj h'
  have hji : j ∉ A.erase i := fun h => h' (mem_of_mem_erase h)
  have h := hm (insert j (A.erase i)) (mem_powersetCard.mpr
    ⟨insert_subset hj ((erase_subset i A).trans ha),
      by rw [card_insert_of_notMem hji,card_erase_add_one hi,hb]⟩)
  rw [sum_insert hji] at h
  linarith [add_sum_erase A x hi]

variable {A S : Finset I} {x y : I → ℝ}

omit [Fintype I] in
lemma Best.maximum (h : Best S A k x) {B : Finset I} (hb : B ⊆ S) (hc : B.card = k) :
    ∑ i ∈ B, x i ≤ ∑ i ∈ A, x i := by
  have hcard : (A \ B).card = (B \ A).card := by
    have h1 := card_sdiff_add_card_inter A B
    have h2 := card_sdiff_add_card_inter B A
    rw [inter_comm] at h2
    have := h.2.1
    omega
  have hsum : ∑ i ∈ B \ A, x i ≤ ∑ i ∈ A \ B, x i := by
    rcases (A \ B).eq_empty_or_nonempty with he|he
    · rw [he,card_empty] at hcard
      rw [he,card_eq_zero.mp hcard.symm]
    obtain ⟨a,ha,hmin⟩ := exists_min_image _ x he
    have e := mem_sdiff.mp ha
    calc
      _ ≤ ∑ _i ∈ B \ A, x a := sum_le_sum fun j hj => h.2.2 a e.1 j
        (hb (mem_sdiff.mp hj).1) (mem_sdiff.mp hj).2
      _ = ∑ _i ∈ A \ B, x a := by rw [sum_const,sum_const,hcard]
      _ ≤ _ := sum_le_sum hmin
  have add (U V : Finset I) : (∑ i ∈ U, x i) = (∑ i ∈ U \ V, x i) + ∑ i ∈ U ∩ V, x i := by
    rw [← sum_union (show Disjoint (U \ V) (U ∩ V) by exact disjoint_left.mpr fun i hi h' => (mem_sdiff.mp hi).2 (mem_inter.mp h').2)]
    congr 1;ext;simp
  rw [add B A,add A B,inter_comm B A]
  exact add_le_add hsum le_rfl

variable (hk : k+1 ≤ Fintype.card I)
def others (i : I) := univ.erase i
lemma room (hk : k+1 ≤ Fintype.card I) (i : I) : k ≤ (others i).card := by
  rw [others,card_erase_of_mem (mem_univ _),card_univ];omega

def chosen (hk : k+1 ≤ Fintype.card I) (i : I) (x : I → ℝ) :=
  (choose_best _ (room hk i) x).choose

def outsiders (hk : k+1 ≤ Fintype.card I) (i : I) (x : I → ℝ) :=
  others i \ chosen hk i x

def threshold (hk : k+1 ≤ Fintype.card I) (i : I) (x : I → ℝ) :=
  (insert 0 ((outsiders hk i x).image x)).max' (insert_nonempty _ _)

lemma chosen_best (i : I) (x : I → ℝ) : Best (others i) (chosen hk i x) k x :=
  (choose_best _ (room hk i) x).choose_spec
lemma nn (i : I) (x : I → ℝ) : 0 ≤ threshold hk i x :=
  le_max' _ _ (mem_insert_self _ _)
lemma below {i : I} {j : I} (hj : j ∈ outsiders hk i x) : x j ≤ threshold hk i x :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ hj))
lemma cases_threshold (i : I) (x : I → ℝ) :
    threshold hk i x = 0 ∨ ∃ j ∈ outsiders hk i x, x j = threshold hk i x := by
  have h := max'_mem (insert 0 ((outsiders hk i x).image x)) (insert_nonempty _ _)
  exact (mem_insert.mp h).imp_right (fun h => mem_image.mp h)
lemma above {i j : I} (hx : ∀ j, 0 ≤ x j) (hj : j ∈ chosen hk i x) : threshold hk i x ≤ x j := by
  rcases cases_threshold hk i x with h|⟨l,hl,he⟩
  · exact h.symm ▸ hx j
  rw [← he]
  exact (chosen_best hk i x).2.2 j hj l (mem_sdiff.mp hl).1 (mem_sdiff.mp hl).2

lemma many {i : I} {a : ℝ} (hx : ∀ j, 0 ≤ x j) (ha : 0 ≤ a)
    (h : a < threshold hk i x) :
    k < ((others i).filter fun j => a < x j).card := by
  rcases cases_threshold hk i x with he|⟨l,hl,he⟩
  · linarith
  have hm := mem_sdiff.mp hl
  have h1 := chosen_best hk i x
  have h2 : insert l (chosen hk i x) ⊆ (others i).filter fun j => a < x j :=
    insert_subset (mem_filter.mpr ⟨hm.1,by linarith⟩) (fun j hj =>
      mem_filter.mpr ⟨h1.1 hj,h.trans_le (above hk hx hj)⟩)
  have h3 := card_le_card h2
  rw [card_insert_of_notMem hm.2,h1.2.1] at h3
  exact h3

lemma few (i : I) (x : I → ℝ) :
    ((others i).filter fun j => threshold hk i x < x j).card ≤ k := by
  refine le_trans ?_ (chosen_best hk i x).2.1.le
  apply card_le_card
  intro j hj
  by_contra hn
  exact (mem_filter.mp hj).2.not_ge (below hk (mem_sdiff.mpr ⟨(mem_filter.mp hj).1,hn⟩))

lemma threshold_le {δ : ℝ} (hd : 0 ≤ δ) (hx : ∀ j, 0 ≤ x j)
    (i : I) (h : ∀ j, j ≠ i → x j - y j ≤ δ) :
    threshold hk i x ≤ threshold hk i y + δ := by
  by_contra! hn
  apply (many hk hx (add_nonneg (nn hk i y) hd) hn).not_ge
  refine (card_le_card ?_).trans (few hk i y)
  intro j hj
  obtain ⟨ha,hb⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨ha,by linarith [h j (mem_erase.mp ha).1]⟩

end SharpMetricCotype.Ranks
