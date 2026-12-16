import SharpMetricCotype.Price.Tree

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Book Endpoint Lower MeasureTheory Noise Projected
namespace Agenda
variable {n b K : ℕ} [NeZero (4*b)] (S : Agenda n b K) {L q C l w α : ℝ}

def payment (l L η α : ℝ) (K : ℕ) :=
  (∑ i ∈ Finset.range K, l^i) * (η*((loss L K/η)^α)*liftCost)

lemma cost_pos (hl : 2 < L) (K : ℕ) : 0 < loss L K := by
  have : 0 < L := by linarith
  unfold loss
  positivity

theorem first (hL : 2 < L) (hr : S.Ready L) (hq : 2 < q)
    (hl : 0 < l) (hu : l < 1) (hc : 0 ≤ C) (ha : liftCost = C*l) (hw : 0 < w)
    (h : payment l L S.η (1-2/q) K + w*liftCost ≤ C*w)
    (k : ℕ) (μ : Fin k → Position n b → ℝ) :
    let N := total l w K (S.levels hL (1-2/q)) (S.aux (1-2/q))
    (∑ i, N (μ i) ^ q) ^ (1/q) ≤ C * signed μ N := by
  have hp : 0 < 1-2/q := sub_pos.mpr ((div_lt_one (by linarith : 0 < q)).mpr hq)
  let err := fun _ : ℕ => S.η*((loss L K/S.η)^(1-2/q))*liftCost
  have hh := Profile.seminorms (S.prof hL) hp
  have hb := liftCost_pos.le
  refine pool_cotype (err:=err) hq.le hl hu hc ha hw.le hh (S.definite hp)
    (by rw [← sum_mul];exact h) μ ?_ ?_ ?_
  · intro t ht hs
    have hh := integratedLift (q:=q) hp hb le_rfl zero_lt_one ht hs μ
      (fun u hu => S.model.last hu)
    simpa only [aux,Model.tower,min_self,zero_mul,add_zero] using! hh
  · intro t ht hs
    have ht' := integratedLift (q:=q) hp hb le_rfl zero_lt_one ht hs μ
      (fun u hu => terminal (R:=S.tree hL K) (e:=coord) (B:=S.model) (j:=K) le_rfl hu)
    simpa only [zero_mul,add_zero] using! ht'
  intro t ht hs i hi
  have h1 := integratedLift hp hb S.ep.le (div_pos (cost_pos hL K) S.ep)
    ht hs μ (fun _ => S.advance hL hr hi) (q:=q)
  have h2 := integratedLift hp hb le_rfl zero_lt_one ht hs μ
    (fun u hu => S.model.last hu) (q:=q)
  simp only [Model.tower,min_self,zero_mul,add_zero] at h2
  refine h1.trans (add_le_add le_rfl ?_)
  have ep := S.ep
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left h2 (mul_nonneg ep.le
    (Real.rpow_pos_of_pos (div_pos (cost_pos hL K) ep) _).le)).trans_eq (mul_assoc _ _ _).symm

def bound (S : Agenda n b K) (l L w α : ℝ) :=
  let E := commonCost S.model S.cost α
  4*α * ((∑ i ∈ Finset.range K, l^i)*((1/α)*(S.M K*(1/b)) + E) +
    l^K/(1-l)*(lastCost (L^K) n (1/b) α + E) + w*S.model.capSum S.cost α K)

lemma short (hL : 2 < L) (ha : 0 < α) (ha' : α < 1)
    (hl : 0 < l) (hu : l < 1) (hw : 0 < w) (x : Position n b) (v : Directions n) :
    4*α * total l w K (S.levels hL α) (S.aux α)
      (delta (S.model.next x v) - delta x) ≤ S.bound l L w α := by
  have h : 0 < L := by linarith
  have he (i) : 0 < S.cost i := one_div_pos.mpr (S.rp i)
  have dim : (Fintype.card (Square.Idx n):ℝ) = 2*S.model.U := by
    change _ = 2*(n:ℝ)
    simp [Square.Idx,mul_comm]
  have hs (i : ℕ) (hi : i ≤ K) := Projected.length_le (R:=S.tree hL i)
    S.translated he (pow_pos h i) S.steps dim S.mono hi ha ha' x v
  have hp := sub_pos.mpr hu
  simp only [bound,total,pool]
  rw [sum_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (sum_le_sum ?_)
    (mul_le_mul_of_nonneg_left ?_ (by positivity))) (mul_le_mul_of_nonneg_left ?_ hw.le)) (by positivity)
  · intro i hi
    have ht := hs i (mem_range.mp hi).le
    rw [ite_eq_left (show i < S.model.K from mem_range.mp hi)] at ht
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  · have ht := hs K le_rfl
    rw [ite_eq_right (show ¬K < S.model.K from lt_irrefl _)] at ht
    exact ht
  have ht := Model.length_le S.translated he S.mono ha ha' x v K
  rw [Model.tower,min_eq_left (show K ≤ S.model.K from le_rfl)] at ht
  exact ht

theorem piece [NeZero b] (hL : 2 < L) (hr : S.Ready L) (hq : 2 < q)
    (hl : 0 < l) (hu : l < 1) (hc : 0 ≤ C) (ha : liftCost = C*l) (hw : 0 < w)
    (h : payment l L S.η (1-2/q) K + w*liftCost ≤ C*w)
    (hk : 0 < K) {d : ℝ} (hd : S.bound l L w (1-2/q) ≤ d) :
    Nonempty (FinitePiece n (4*b) q C d) := by
  let α := 1-2/q
  have hp : 0 < α := sub_pos.mpr ((div_lt_one (by linarith : 0 < q)).mpr hq)
  have ht : α < 1 := sub_lt_self _ (div_pos (by norm_num) (by linarith : 0 < q))
  let N := S.levels hL α
  let V := S.aux α
  let _ : Norm (Position n b → ℝ) := ⟨total l w K N V⟩
  have hh : Seminorms N := Profile.seminorms (S.prof hL) hp
  have hv := S.definite hp
  have core := poolCore K hl hu hw hh hv
  let f := fun x : Position n b => (4*α) • delta x
  have hn (x y) : ‖f x - f y‖ = 4*α * total l w K N V (delta x - delta y) := by
    unfold f
    rw [← smul_sub,core.norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 4*α)]
    rfl
  refine ⟨Price.bundle core (S.first hL hr hq hl hu hc ha hw h) f ?_ ?_⟩
  · intro x j
    rw [hn]
    let ν := delta (x+axis (4*b) j) - delta x
    have he : 1/α * (1/4) ≤ N 0 ν := Profile.far hp (S.far x j)
    have h0 := single_le_sum (f:=fun i => l^i*N i ν) (fun i _ =>
      mul_nonneg (by positivity) (hh.nn i _)) (mem_range.mpr hk)
    rw [pow_zero,one_mul] at h0
    have hu' := sub_pos.mpr hu
    have h1 : 1/α * (1/4) ≤ total l w K N V ν :=
      ((he.trans h0).trans (le_add_of_nonneg_right (mul_nonneg
        (by positivity : 0 ≤ l^K/(1-l)) (hh.nn _ _)))).trans
          (le_add_of_nonneg_right (mul_nonneg hw.le (hv.nn _)))
    exact le_trans (le_of_eq (show (1:ℝ) = 4*α*(1/α*(1/4)) by field_simp))
      (mul_le_mul_of_nonneg_left h1 (by positivity))
  intro x v
  rw [hn]
  exact (S.short hL hp ht hl hu hw x v).trans hd

end Agenda

end SharpMetricCotype.Price
