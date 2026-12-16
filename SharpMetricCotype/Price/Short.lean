import SharpMetricCotype.Price.Residual
import SharpMetricCotype.Book.Lengths

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Book Endpoint Lower MeasureTheory Noise
namespace Projected
variable {X Ω Z W J I : Type} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    [Fintype I] {A u L τ : ℝ} {j k : ℕ}
    {B : Model X Ω Z W J} {e : Z → I → ℝ} {R : Channel A}
    {P : Field X Ω (I → R.Z)}

variable {c : J → ℝ}

def reading (B : Model X Ω Z W J) (A u : ℝ) (j : ℕ) :=
  if j < B.K then B.M B.K * B.Δ else capped (A*(Real.sqrt (2*B.U)*B.Δ)) (A*B.Δ) u

lemma read_change (ha : 0 ≤ A) (he : Steps B e) (hn : (Fintype.card I:ℝ) = 2*B.U)
    (hm : ∀ i ≤ B.K, B.M i ≤ B.M B.K) (h : Good B e R j u P)
    (x : X) (v : W) (y : Ω) :
    |R.mean (e (B.p (B.next x v))) (P x y) - localMean B e R P x y| ≤ reading B A u j := by
  have hd := B.dp
  unfold reading
  split
  · rename_i hj
    refine ((h.early hj).2 _ _ _).trans (mul_le_mul (hm _ hj.le)
      ((dist_pi_le_iff hd.le).mpr fun i => ?_) dist_nonneg (zero_le_one.trans (B.mp _)))
    rw [Real.dist_eq]
    exact he x v i
  refine le_min (Channel.translate (h.fiber x y) (h.bound x y) (by positivity) ?_) ?_
  · refine le_trans (sum_le_sum (s:=univ) (g:=fun _ => (A*B.Δ)^2)
      fun i _ => pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (he x v i) ha) 2) ?_
    rw [sum_const,card_univ,nsmul_eq_mul,hn,mul_pow A (Real.sqrt _ * _),
      mul_pow (Real.sqrt _),Real.sq_sqrt (by linarith [B.up] : 0 ≤ 2*B.U)]
    exact le_of_eq (by ring)
  rw [abs_sub_comm]
  exact Channel.couple (h.fiber x y) (h.lip x y) ha hd.le (he x v)

lemma diff (ht : B.Translates c) (ha : 0 ≤ A) (he : Steps B e)
    (hn : (Fintype.card I:ℝ) = 2*B.U) (hm : ∀ i ≤ B.K, B.M i ≤ B.M B.K)
    (h : Good B e R j u P) (x : X) (v : W) (S : Finset J) :
    out B e R P (B.next x v) - out B e R P x ≤ reading B A u j +
      ((j+1:ℝ)*u)*B.toll B.η S + ∑ i ∈ S, c i := by
  let x' := B.next x v
  let g := localMean B e R P
  let f := fun y => R.mean (e (B.p x')) (P x y)
  have hf : Measurable f := Channel.mean_meas (R:=R) (h.meas x) (h.bound x) _
  have hb : ∀ y, |f y| ≤ 1 := fun y => Channel.mean_bound (R:=R) (h.fiber x y) (h.bound x y) _
  obtain ⟨d,hi,hd,hd'⟩ := h.compare e x v S
  have hc : |B.law.av (fun y => f (B.move x v S y)) - B.law.av (g x')| ≤
      ((j+1:ℝ)*u)*B.toll B.η S := by
    rw [← Average.sub]
    exact (B.law.major ((Ranks.bounded _ (hf.comp (B.moved x v S))
      (fun y => hb _)).sub (Ranks.bounded _ (h.meas_mean e x') (h.value e x'))) hi hd').trans hd
  have hr : |B.law.av f - B.law.av (g x)| ≤ reading B A u j := by
    rw [← Average.sub]
    exact B.law.bound (hf.sub (h.meas_mean e x)) (read_change ha he hn hm h x v)
  have htr := ht x v S f hf hb
  change B.law.av (g x') - B.law.av (g x) ≤ _
  linarith only [(abs_le.mp hc).1,(abs_le.mp hr).2,(abs_le.mp htr).2]

def rates (B : Model X Ω Z W J) : Option (Option J) → ℝ
  | none => 2/B.U
  | some none => (B.K+1:ℝ)*B.Δ * B.η
  | some (some i) => (B.K+1:ℝ)*B.Δ * B.D i

lemma caps (ht : B.Translates c) (ha : ∀ i, 0 < c i) (hA : 0 < A) (he : Steps B e)
    (hn : (Fintype.card I:ℝ) = 2*B.U)
    (hm : ∀ i ≤ B.K, B.M i ≤ B.M B.K) (hj : j ≤ B.K)
    (x : X) (v : W) (u : ℝ) (hu : 1 ≤ u) (f : X → ℝ)
    (hf : ((raw B e R j).test u).ok f) :
    f (B.next x v) - f x ≤ reading B A u j +
      ∑ i, capped (Model.ceiling c i) (rates B i) u := by
  have hd := B.dp
  have hp : 0 < B.U := zero_lt_one.trans_le B.up
  have hc := B.ep
  have hm' := zero_lt_one.trans_le (B.mp B.K)
  have hu' := zero_lt_one.trans_le hu
  have h2 := ((raw B e R j).test u).bound hf
  have hle : f (B.next x v) - f x ≤ 2 := by
    linarith [(abs_le.mp (h2 x)).1,(abs_le.mp (h2 (B.next x v))).2]
  have hh : 0 ≤ ∑ i, capped (c i) ((B.K+1:ℝ)*B.Δ * B.D i) u :=
    sum_nonneg fun i _ => le_min (ha i).le (mul_nonneg hu'.le (mul_nonneg (by positivity) (B.Dp _).le))
  have hnn : 0 ≤ reading B A u j := by unfold reading capped; split <;> positivity
  simp only [Fintype.sum_option,Model.ceiling,rates,capped]
  unfold capped at hh
  by_cases h : B.U ≤ u
  · rw [min_eq_left (show 2 ≤ u*(2/B.U) by field_simp;linarith)]
    have hpos : 0 ≤ min 2 (u * ((B.K+1:ℝ)*B.Δ * B.η)) := by positivity
    linarith
  have hp' : 0 ≤ min 2 (u * (2/B.U)) := by positivity
  by_cases hu2 : 2 ≤ u * ((B.K+1:ℝ)*B.Δ * B.η)
  · rw [min_eq_left hu2]; linarith
  rw [min_eq_right (le_of_not_ge hu2)]
  obtain ⟨P,hP,rfl,_⟩ := realize B e R hu'.le (lt_of_not_ge h) hf
  obtain ⟨I,hI⟩ := Model.split_caps (A := c) (fun i => (B.K+1:ℝ)*B.Δ * B.D i) u
  rw [← mul_sum] at hI
  unfold capped at hI
  have HH := diff ht hA.le he hn hm hP x v I
  have hs : 0 ≤ B.toll B.η I := B.toll_nn hc.le I
  have hkk := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr hj : (j:ℝ) ≤ B.K) 1) hu'.le) hs
  unfold Model.toll at HH hkk
  linarith only [HH,hI,hp',hkk]


def commonCost (B : Model X Ω Z W J) (c : J → ℝ) (α : ℝ) :=
  2^(1-α)*(2/B.U)^α * scale α +
    (2^(1-α)*(((B.K+1:ℝ)*B.Δ)*B.η)^α * scale α +
    ∑ i, (c i)^(1-α) * (((B.K+1:ℝ)*B.Δ)*B.D i)^α * scale α)

def lastCost (A n Δ α : ℝ) :=
  (A*(Real.sqrt (2*n)*Δ))^(1-α)*(A*Δ)^α * scale α

lemma length_le [Fintype X] {α : ℝ} (ht : B.Translates c) (ha : ∀ i, 0 < c i)
    (hA : 0 < A) (he : Steps B e) (hn : (Fintype.card I:ℝ) = 2*B.U)
    (hm : ∀ i ≤ B.K, B.M i ≤ B.M B.K) (hj : j ≤ B.K)
    (hα : 0 < α) (hα' : α < 1) (x : X) (v : W) :
    (raw B e R j).level α (delta (B.next x v) - delta x) ≤
      (if j < B.K then (1/α)*(B.M B.K*B.Δ) else lastCost A B.U B.Δ α) + commonCost B c α := by
  have hd := B.dp
  have hp : 0 < B.U := zero_lt_one.trans_le B.up
  have hc := B.ep
  have h1 : ∀ i, 0 < Model.ceiling c i := by rintro (_|(_|i)) <;> simp [Model.ceiling,ha]
  have h2 : ∀ i, 0 < rates B i := by
    rintro (_|(_|i)) <;> simp only [rates]
    · positivity
    · positivity
    have := B.Dp i
    positivity
  have HH := caps (R:=R) ht ha hA he hn hm hj x v
  split
  · rename_i hearly
    simp only [reading,hearly,↓reduceIte] at HH
    refine (Profile.near hα hα' h1 h2 HH).trans ?_
    simp [capCost,commonCost,Fintype.sum_option,Model.ceiling,rates,add_left_comm]
  rename_i hlast
  let U := fun i => Option.elim i (A*(Real.sqrt (2*B.U)*B.Δ)) (Model.ceiling c)
  let V := fun i => Option.elim i (A*B.Δ) (rates B)
  refine le_trans (Profile.near (P:=raw B e R j) hα hα' (U:=U) (V:=V) (B:=0) ?_ ?_ ?_) ?_
  · rintro (_|i)
    · change 0 < A*(Real.sqrt (2*B.U)*B.Δ)
      positivity
    exact h1 i
  · rintro (_|i)
    · exact mul_pos hA hd
    exact h2 i
  · intro u hu f hf
    rw [zero_add,Fintype.sum_option]
    simpa only [reading,hlast,↓reduceIte,U,V,Option.elim] using HH u hu f hf
  simp [capCost,commonCost,Fintype.sum_option,U,V,Option.elim,Model.ceiling,rates,lastCost,add_left_comm]

end Projected

end SharpMetricCotype.Price
