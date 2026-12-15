import SharpMetricCotype.Gaussian.Segment
noncomputable section
open Finset Real MeasureTheory
open scoped BigOperators Topology
namespace SharpMetricCotype.Gaussian
open Endpoint
variable {I : Type} [Fintype I] {J : Type} [Fintype J] {τ L r s t δ η n : ℝ}

def clip (x : ℝ) := max 0 (min 1 x)
lemma clip_range (x : ℝ) : clip x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
lemma clip_le (x y : ℝ) : |clip x - clip y| ≤ |x-y| := by
  have h := abs_le.mp (le_refl |x-y|)
  simp only [clip,max_def,min_def,abs_le]
  split_ifs <;> constructor <;> linarith [abs_nonneg (x-y)]

variable {S : J → ℕ} {T R : J → ℝ}
variable (p : ∀ j, Score I (S j) L (T j))
def F (w : I → ℝ) := ∑ j, (p j).H w
def Z (w : I → ℝ) (y : J → I → ℝ) := ∑ j, dot ((p j).G w) (y j)
def height (u : ℝ) (w : I → ℝ) (y : J → I → ℝ) :=
  if F p w ≤ 4 then clip (u - F p w - Z p w y) else 0

lemma height_range (u : ℝ) (w : I → ℝ) (y : J → I → ℝ) :
    height p u w y ∈ Set.Icc (0:ℝ) 1 := by
  unfold height;split;exact clip_range _;exact ⟨le_rfl,zero_le_one⟩

lemma height_zero {u : ℝ} (hu : 1 ≤ u) (y : J → I → ℝ) :
    height p u 0 y = 1 := by
  simp [height,F,Z,dot,Score.zero,Score.flat,clip,min_eq_left hu]

lemma good {u : ℝ} {w : I → ℝ} {y : J → I → ℝ} (hh : 0 < height p u w y) (j : J) :
    (univ.filter fun i => T j < |w i|).card < S j := by
  rw [height] at hh
  split at hh
  · by_contra! hn
    have hb : (p j).H w ≤ F p w := single_le_sum (f := fun i => (p i).H w)
      (fun i _ => (p i).nn w) (mem_univ j)
    linarith [(p j).detects w hn]
  linarith

lemma measurable_height (u : ℝ) :
    Measurable (fun z : (I → ℝ) × (J → I → ℝ) => height p u z.1 z.2) := by
  have hf : Continuous (fun z : (I → ℝ) × (J → I → ℝ) => F p z.1) :=
    continuous_finsetSum _ fun j _ => (p j).cont.comp continuous_fst
  have hz : Continuous (fun z : (I → ℝ) × (J → I → ℝ) => Z p z.1 z.2) :=
    continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ =>
      (((p j).grad i).comp continuous_fst).mul
        ((continuous_apply i).comp ((continuous_apply j).comp continuous_snd))
  unfold height
  apply Measurable.ite (measurableSet_le hf.measurable measurable_const) _ measurable_const
  exact (continuous_const.max (continuous_const.min
    ((continuous_const.sub hf).sub hz))).measurable

lemma uncut {u : ℝ} (hu : u ≤ 2) {w : I → ℝ} {y : J → I → ℝ} (hz : |Z p w y| ≤ 1) :
    height p u w y = clip (u - F p w - Z p w y) := by
  rw [height];split
  · rfl
  rw [clip,max_eq_left ((min_le_right _ _).trans (by linarith [(abs_le.mp hz).1]))]

lemma support (w : I → ℝ) (y : J → I → ℝ) (h : 0 < height p 1 w y) :
    height p 2 w y = 1 := by
  unfold height clip at *
  split_ifs at * with hh
  · have hm := ((lt_max_iff.mp h).resolve_left (lt_irrefl _)).trans_le (min_le_right _ _)
    rw [min_eq_left (by linarith),max_eq_right zero_le_one]
  linarith

variable [DecidableEq J]
def shift (M : Finset J) (v : I → ℝ) (y : J → I → ℝ) :=
  fun j => if j ∈ M then y j+v else y j

omit [Fintype I] [Fintype J] in
lemma shift_cont (M : Finset J) (v : I → ℝ) : Continuous (shift M v) := by
  apply continuous_pi
  intro j
  by_cases h : j ∈ M
  · simp only [shift,ite_eq_left h];exact (continuous_apply j).add continuous_const
  simp only [shift,ite_eq_right h];exact continuous_apply j

end SharpMetricCotype.Gaussian
