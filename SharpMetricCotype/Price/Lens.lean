import SharpMetricCotype.Price.Reading

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Endpoint Lower
namespace Bits

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] {s : ℕ} {r : ℝ}

lemma mix_delta (hr : 1 ≤ r) (x : S → I → UnitBit) (u v : S)
    (z : I → Bool) (T : Finset I) (w : I → Bool) :
    mix x (mass hr x (delta u - delta v) z) T w =
    observation hr (x u) z * read T (x u) w - observation hr (x v) z * read T (x v) w := by
  rw [← pair_delta u v (fun a => observation hr (x a) z * read T (x a) w)]
  unfold mix mass pair
  exact sum_congr rfl fun _ _ => by ring

lemma read_unit (x : I → UnitBit) (T : Finset I) : tv (read T x) = 1 := by
  simp only [tv,abs_of_nonneg (read_nonneg _ _ _),read_sum]

theorem near (hr : 1 ≤ r) (x : S → I → UnitBit) (u v : S) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ T : Finset I, T.card ≤ s → 4*Real.sqrt (distSq T (x u) (x v)) ≤ B) :
    reading hr x s (delta u - delta v) ≤
      Real.sqrt (distSq univ (x u) (x v))/r + B := by
  let A := observation hr (x u)
  let D := observation hr (x v)
  have ha (z) : 0 ≤ A z := (bitObs.tensor I).pos _ _
  have hp (z : I → Bool) : peak x (mass hr x (delta u - delta v) z) s ≤
      |(A-D) z| + B * A z := by
    apply peak_le
    intro T ht
    have he : mix x (mass hr x (delta u - delta v) z) T =
        (A z - D z) • read T (x v) + A z • (read T (x u) - read T (x v)) := by
      ext w
      simp only [mix_delta,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,A,D]
      ring
    rw [he]
    refine (tv_add _ _).trans ?_
    rw [tv_smul,tv_smul,read_unit,mul_one,abs_of_nonneg (ha z),mul_comm B]
    exact add_le_add_right (mul_le_mul_of_nonneg_left ((read_dist _ _ _).trans (h T ht))
      (ha z)) _
  refine (eu_mono (fun _ => peak_nn _ _ _) hp).trans ((eu_add _ _).trans ?_)
  rw [eu_scale _ hb,show size A = 1 from (bitObs.tensor I).one _,mul_one,
    show size (fun i => |(A-D) i|) = size (A-D) by simp [size]]
  exact add_le_add_left (observation_dist hr _ _) _

lemma disjoint (x y : I → UnitBit) {i : I} (h : |(x i).val - (y i).val| = 1)
    (z : I → Bool) : read {i} x z = 0 ∨ read {i} y z = 0 := by
  have hz (v : I → UnitBit) (hv : bitObs.root (v i) (z i) = 0) : read {i} v z = 0 := by
    rw [read_prod]
    exact prod_eq_zero (mem_univ i) (by simp [hv])
  suffices bitObs.root (x i) (z i) = 0 ∨ bitObs.root (y i) (z i) = 0 from
    this.imp (hz x) (hz y)
  obtain ⟨hx,hx'⟩ := (x i).property
  obtain ⟨hy,hy'⟩ := (y i).property
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with h|h
  · cases z i <;> norm_num [bitObs,bit,show (x i).val = 1 by linarith,
      show (y i).val = 0 by linarith]
  · cases z i <;> norm_num [bitObs,bit,show (x i).val = 0 by linarith,
      show (y i).val = 1 by linarith]

theorem far (hr : 1 ≤ r) (x : S → I → UnitBit) (u v : S) (hs : 1 ≤ s)
    {i : I} (h : |(x u i).val - (x v i).val| = 1) :
    Real.sqrt 2 ≤ reading hr x s (delta u - delta v) := by
  let A := observation hr (x u)
  let D := observation hr (x v)
  have ha (z) : 0 ≤ A z := (bitObs.tensor I).pos _ _
  have hd (z) : 0 ≤ D z := (bitObs.tensor I).pos _ _
  have hp (z : I → Bool) : A z + D z ≤ peak x (mass hr x (delta u - delta v) z) s := by
    refine le_trans ?_ (le_peak _ _ (T:={i}) (by simpa))
    have he (w : I → Bool) :
        |mix x (mass hr x (delta u - delta v) z) {i} w| =
        A z * read {i} (x u) w + D z * read {i} (x v) w := by
      rw [mix_delta]
      change |A z * _ - D z * _| = _
      rcases disjoint (x u) (x v) h w with hh|hh
      · rw [hh,mul_zero,zero_sub,abs_neg,abs_of_nonneg (mul_nonneg (hd z) (read_nonneg _ _ _)),zero_add]
      · rw [hh,mul_zero,sub_zero,abs_of_nonneg (mul_nonneg (ha z) (read_nonneg _ _ _)),add_zero]
    simp only [tv,he,sum_add_distrib,← mul_sum,read_sum,mul_one,le_refl]
  refine le_trans ?_ (eu_mono (fun z => add_nonneg (ha z) (hd z)) hp)
  apply Real.sqrt_le_sqrt
  have hu : ∑ z, A z ^ 2 = 1 := (bitObs.tensor I).unit _
  have hv : ∑ z, D z ^ 2 = 1 := (bitObs.tensor I).unit _
  rw [show (2:ℝ) = (∑ z, A z ^ 2) + ∑ z, D z ^ 2 by rw [hu,hv]; norm_num,
    ← sum_add_distrib]
  exact sum_le_sum fun z _ => by nlinarith [mul_nonneg (ha z) (hd z)]

end Bits

end SharpMetricCotype.Price
