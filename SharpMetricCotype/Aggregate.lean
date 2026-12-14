module

public import SharpMetricCotype.Growth

@[expose] public section
noncomputable section
namespace SharpMetricCotype
open MeasureTheory ProbabilityTheory Finset Enflo
open scoped ENNReal BigOperators
universe u
variable {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {k n m : ℕ} {h K A q : ℝ}

def MomentType (Y : Type u) [NormedAddCommGroup Y] (q C : ℝ) : Prop :=
  ∀ {b : ℕ} (v : Fin b → Y), ∑ i, ‖v i‖^q ≤ C^q * 𝔼 σ, ‖rademacherSum v σ‖^q

variable {p t : ℕ} {C : ℝ}

theorem split_blocks {l : ℕ} (hl : l ≤ p) :
    blocks (p-l) t * blocks l t = blocks p t := by
  unfold blocks width
  rw [← mul_pow, ← pow_add, Nat.sub_add_cancel hl]

def slots (p t : ℕ) (l : Fin (p+1)) :
    Fin (blocks p t) ≃ Fin (blocks (p-l.val) t) × Fin (blocks l.val t) :=
  (finCongr (split_blocks (t := t) (Nat.le_of_lt_succ l.isLt)).symm).trans
    finProdFinEquiv.symm

omit [CompleteSpace Y] in
theorem score_total {G : Lat (blocks p t) → Y} (ha : ∀ a, ‖G a‖ ≤ A)
    (hK : 0 ≤ K) (hl : LipLat G K) (ht : 1 ≤ t)
    (hC : 0 ≤ C) (hq : 2 ≤ q) (hc : MomentType Y q C) (l : Fin (p+1)) :
    ∑ i, ((width l.val t : ℝ) * ‖score (width l.val t) G i‖)^q ≤
      (C^q * 4^q) * ((width p t : ℝ)^q * K^q) := by
  let h : ℝ := width l.val t
  have hh : 0 < h := by
    have : 0 < t := ht
    unfold h width
    positivity
  have hb : (blocks l.val t : ℝ) = h^2 := by simp [blocks,h]
  have hq0 : 0 ≤ q := by linarith
  let e := slots p t l
  let w := fun i => (h * ‖score h G i‖)^q
  have hs (a : Fin (blocks (p-l.val) t)) :
      ∑ j, w (e.symm (a,j)) ≤ h^q * (C^q * (4*K)^q) := by
    let r : Fin (blocks l.val t) ↪ Fin (blocks p t) :=
      ⟨fun j => e.symm (a,j),fun i j hij => (Prod.mk.inj (e.symm.injective hij)).2⟩
    let v := fun j => score h G (r j)
    change ∑ j, (h * ‖v j‖)^q ≤ _
    simp_rw [Real.mul_rpow hh.le (norm_nonneg _)]
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (hc v).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact expect_le univ_nonempty (fun σ _ => Real.rpow_le_rpow (norm_nonneg _)
      (masked_signed hh hb r ha hK hl σ) hq0)
  change ∑ i, w i ≤ _
  rw [← e.symm.sum_comp w, Fintype.sum_prod_type]
  refine (sum_le_sum (fun a _ => hs a)).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have ht' : (blocks p t : ℝ) = (blocks (p-l.val) t : ℝ) * h^2 := by
    rw [← hb, ← Nat.cast_mul,split_blocks (Nat.le_of_lt_succ l.isLt)]
  have hh' : h^q = h^(q-2) * h^2 := by
    rw [← Real.rpow_two, ← Real.rpow_add hh,sub_add_cancel]
  have hH : 1 ≤ (width p t : ℝ) := by
    exact_mod_cast (Nat.one_le_pow _ _ ht : 1 ≤ t^p)
  have hle : h ≤ (width p t : ℝ) := by
    unfold h width
    exact_mod_cast (Nat.pow_le_pow_right ht (Nat.le_of_lt_succ l.isLt))
  have ht'' : (width p t : ℝ)^q = (width p t : ℝ)^(q-2) * (blocks p t : ℝ) := by
    rw [blocks, Nat.cast_pow, ← Real.rpow_two, ← Real.rpow_add (by linarith : 0 < (width p t : ℝ)),sub_add_cancel]
  rw [ht'', ht',hh',Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hK]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hh.le hle (by linarith : 0 ≤ q-2))
      (by positivity)) (by positivity)) (by positivity))
  exact le_of_eq (by ring)

open Flow
def budget (q C : ℝ) : ℕ → ℝ
  | 0 => 1
  | l+1 => 3^q * (C^q * 4^q + (2*firstMoment)^q + (2*(firstMoment+2))^q * budget q C l)

theorem budget_nn (q C : ℝ) (hC : 0 ≤ C) (l : ℕ) : 0 ≤ budget q C l := by
  have hf := firstMoment_nonneg
  induction l with
  | zero => simp [budget]
  | succ l ih => rw [budget]; positivity

theorem budget_step {D W : Fin k → ℝ} {M : ℝ} {l : ℕ} (hq : 2 ≤ q) (hK : 0 ≤ K)
    (hd : ∀ i, 0 ≤ D i) (hw : ∀ i, 0 ≤ W i) (hh : 0 ≤ h)
    (hk : (k:ℝ) * K^q ≤ M)
    (hs : ∑ i, (h * W i)^q ≤ (C^q * 4^q) * M)
    (hu : ∑ i, (D i)^q ≤ budget q C l * M) :
    ∑ i, (nextD h K (D i) (W i))^q ≤ budget q C (l+1) * M := by
  have hf := firstMoment_nonneg
  have hi (i : Fin k) : (nextD h K (D i) (W i))^q ≤
      3^q * ((h*W i)^q + (2*firstMoment)^q * K^q + (2*(firstMoment+2))^q * (D i)^q) := by
    have h1 := hd i
    have h2 := hw i
    have he := three_terms (by linarith : 0 ≤ q) (h*W i) ((2*firstMoment)*K)
      ((2*(firstMoment+2))*D i)
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
      Real.mul_rpow (by positivity : 0 ≤ 2*firstMoment) hK,
      Real.mul_rpow (by positivity : 0 ≤ 2*(firstMoment+2)) h1] at he
    exact he
  refine (sum_le_sum (fun i _ => hi i)).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_sum,budget]
  have h1 := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ (2*firstMoment)^q)
  have h2 := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (2*(firstMoment+2))^q)
  rw [mul_assoc (3^q : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hs,h1,h2]

end SharpMetricCotype
