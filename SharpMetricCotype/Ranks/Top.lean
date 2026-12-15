import SharpMetricCotype.Ranks.Order
noncomputable section
open Finset MeasureTheory Real
open scoped BigOperators Topology
namespace SharpMetricCotype.Ranks

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {ρ T : ℝ}

variable (hk : k+1 ≤ Fintype.card I) {x y : I → ℝ}

def picks (hk : k+1 ≤ Fintype.card I) (x : I → ℝ) :=
  (choose_best univ (by simpa using hk : k+1 ≤ (univ : Finset I).card) (fun j => |x j|)).choose
def top (hk : k+1 ≤ Fintype.card I) (T : ℝ) (x : I → ℝ) :=
  ∑ i ∈ picks hk x, min T |x i|
def cut (hk : k+1 ≤ Fintype.card I) (i : I) (x : I → ℝ) :=
  threshold hk i (fun j => |x j|)
lemma cut_nn (i : I) (x : I → ℝ) : 0 ≤ cut hk i x := nn hk i _
lemma cut_change (i : I) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ j, j ≠ i → |x j - y j| ≤ d) : |cut hk i x-cut hk i y| ≤ d := by
  have e := threshold_le hk (x := fun j => |x j|) (y := fun j => |y j|)
    hd (fun _ => abs_nonneg _) i fun j hj =>
      (le_abs_self _).trans ((abs_abs_sub_abs_le_abs_sub _ _).trans (h j hj))
  have e' := threshold_le hk (x := fun j => |y j|) (y := fun j => |x j|)
    hd (fun _ => abs_nonneg _) i fun j hj =>
      (le_abs_self _).trans ((abs_abs_sub_abs_le_abs_sub _ _).trans (by rw [abs_sub_comm];exact h j hj))
  unfold cut
  rw [abs_le];constructor <;> linarith
lemma cut_lip (i : I) (x y : I → ℝ) : |cut hk i x-cut hk i y| ≤ ‖x-y‖ :=
  cut_change hk i (norm_nonneg _) (fun j _ => norm_le_pi_norm (x-y) j)

lemma cut_cont (i : I) : Continuous (cut hk i) := by
  refine LipschitzWith.continuous (K := 1) ?_
  intro x y
  simpa [edist_dist,Real.dist_eq,dist_eq_norm] using
    (ENNReal.ofReal_le_ofReal (cut_lip hk i x y))

lemma optimal (x : I → ℝ) :
    Best univ (picks hk x) (k+1) (fun i => |x i|) :=
  (choose_best univ (by simpa using hk : k+1 ≤ (univ : Finset I).card) (fun j => |x j|)).choose_spec
lemma places (x : I → ℝ) : (picks hk x).card = k+1 := (optimal hk x).2.1
omit [DecidableEq I] in
lemma clipped_best {B : Finset I} (h : Best univ B (k+1) (fun j => |x j|)) (T : ℝ) :
    Best univ B (k+1) (fun j => min T |x j|) :=
  ⟨h.1,h.2.1,fun i hi j hj ht => min_le_min le_rfl (h.2.2 i hi j hj ht)⟩

lemma top_le (x : I → ℝ) (T : ℝ) {B : Finset I} (he : B.card = k+1) :
    ∑ j ∈ B, min T |x j| ≤ top hk T x :=
  (clipped_best (optimal hk x) T).maximum (subset_univ _) he

lemma winner (x : I → ℝ) (i : I) (h : cut hk i x < |x i|) : i ∈ picks hk x := by
  by_contra hn
  have he : picks hk x ⊆ ((others i).filter (fun j => cut hk i x < |x j|)) := by
    intro j hj
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨by rintro rfl; contradiction,mem_univ _⟩,
      h.trans_le ((optimal hk x).2.2 j hj i (mem_univ _) hn)⟩
  have h1 := (card_le_card he).trans (few hk i _)
  rw [places] at h1;omega

lemma top_swap (i : I) (h : ∀ j, j ≠ i → y j = x j) (T : ℝ) :
    top hk T y = min T (max |y i| (cut hk i x)) +
      ∑ j ∈ chosen hk i (fun l => |x l|), min T |x j| := by
  let A := chosen hk i (fun l => |x l|)
  have ha : Best (others i) A k (fun l => |x l|) := chosen_best hk i _
  have ho (j : I) (hj : j ∈ A) : j ≠ i := (mem_erase.mp (ha.1 hj)).1
  have hx (j : I) (hj : j ≠ i) (hn : j ∉ A) : |y j| ≤ cut hk i x := by
    rw [h j hj]
    exact below hk (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hj,mem_univ _⟩,hn⟩)
  obtain ⟨l,hl,hl',hh⟩ : ∃ l, l ∉ A ∧ |y l| = max |y i| (cut hk i x) ∧
      (∀ j, j ∉ insert l A → |y j| ≤ cut hk i x) := by
    rcases le_or_gt (cut hk i x) |y i| with hg|hg
    · exact ⟨i,fun h' => ho _ h' rfl,(max_eq_left hg).symm,fun j hj =>
        hx j (ne_of_mem_of_not_mem (mem_insert_self _ _) hj).symm
          (fun h' => hj (mem_insert_of_mem h'))⟩
    rcases cases_threshold hk i (fun j => |x j|) with he|⟨l,hl,he⟩
    · unfold cut at hg;linarith [abs_nonneg (y i)]
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hl
    refine ⟨l,h₂,?_,?_⟩
    · rw [max_eq_right hg.le,h l (mem_erase.mp h₁).1];exact he
    intro j hj
    by_cases he : j = i
    · rw [he];exact hg.le
    exact hx j he fun h' => hj (mem_insert_of_mem h')
  have hm : Best univ (insert l A) (k+1) (fun j => |y j|) := by
    refine ⟨subset_univ _,by rw [card_insert_of_notMem hl,ha.2.1],?_⟩
    intro j hj q _ hq
    refine (hh q hq).trans ?_
    dsimp only
    rcases mem_insert.mp hj with rfl|hj
    · rw [hl'];exact le_max_right _ _
    rw [h j (ho j hj)]
    exact above hk (fun _ => abs_nonneg _) hj
  have e : top hk T y = ∑ j ∈ insert l A, min T |y j| :=
    le_antisymm ((clipped_best hm T).maximum (subset_univ _) (places hk y)) (top_le hk y T hm.2.1)
  rw [e,sum_insert hl,hl']
  exact congrArg (_ + ·) (sum_congr rfl fun j hj => by rw [h j (ho j hj)])

end SharpMetricCotype.Ranks
