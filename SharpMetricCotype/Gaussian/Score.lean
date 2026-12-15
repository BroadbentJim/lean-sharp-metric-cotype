import SharpMetricCotype.Gaussian.Projection
noncomputable section
open Finset Real MeasureTheory
open scoped BigOperators Topology
namespace SharpMetricCotype.Gaussian
open Endpoint
variable {I : Type} [Fintype I] {J : Type} [Fintype J] {τ L r s t δ η n : ℝ}

open Ranks

structure Score (I : Type) [Fintype I] (s : ℕ) (L τ : ℝ) where
  H : (I → ℝ) → ℝ
  G : (I → ℝ) → I → ℝ
  cont : Continuous H
  grad : ∀ i, Continuous (fun w => G w i)
  nn : ∀ w, 0 ≤ H w
  zero : H 0 = 0
  flat : G 0 = 0
  detects : ∀ w, s ≤ (univ.filter fun i => τ < |w i|).card → 6 ≤ H w
  one : ∀ w, ∑ i, |G w i| ≤ 8/τ
  two : ∀ w, size (G w) ≤ 8/(τ*√(s:ℝ))
  lip : ∀ w v, size (G (w+v) - G w) ≤ 1024*L*‖v‖/(τ^2*√(s:ℝ))
  along : ∀ w v (t : ℝ), HasDerivAt (fun u : ℝ => H (w+u • v))
    (dot (G (w+t • v)) v) t

lemma scores {k : ℕ} (hk : k+1 ≤ Fintype.card I) (hτ : 0 < τ)
    (hl : 1 ≤ L) (hd : (Fintype.card I : ℝ) ≤ exp L) :
    Nonempty (Score I (k+1) L τ) := by
  classical
  let s : ℝ := ↑(k+1:ℕ)
  have hs : 1 ≤ s := by unfold s;norm_cast;omega
  have hs0 : 0 < s := by linarith
  have hp : 0 < L := by linarith
  let ρ := τ/(16*L)
  have hρ : 0 < ρ := by unfold ρ;positivity
  obtain ⟨hA,g,hg,h1,h2,h3,h4,h5,h6⟩ := noisy_ranks hk hρ hτ
  let f := A hk ρ τ
  let G := fun w i => 8/τ*g w i
  have hc : 0 < 8/τ := by positivity
  obtain ⟨ha,hb⟩ := contDiff_one_iff_fderiv.mp hA
  refine ⟨⟨fun w => 8/τ*(f w-f 0),G,continuous_const.mul (hA.continuous.sub continuous_const),
    ?_,fun w => mul_nonneg hc.le (sub_nonneg.mpr (h4 w)),by simp,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i
    have he : (fun w => g w i) =
        fun w => fderiv ℝ f w (Pi.single i 1) := by
      ext w
      simp [f,hg,Pi.single_apply]
    unfold G
    refine continuous_const.mul ?_
    rw [he]
    exact hb.clm_apply continuous_const
  · ext i;simp [G,h5]
  · intro w hw
    obtain ⟨B,hB,hk'⟩ := Finset.exists_subset_card_eq hw
    have hb' : s*τ ≤ top hk τ w := by
      refine le_trans ?_ (top_le hk w τ hk')
      rw [sum_congr (s₂ := B) (g := fun _ => τ) rfl
        (fun i hi => min_eq_left ((mem_filter.mp (hB hi)).2.le)),sum_const,nsmul_eq_mul,hk']
    have hr : τ ≤ R hk τ w := (le_div_iff₀ hs0).mpr (by rw [mul_comm];exact hb')
    have hz : R hk τ 0 = 0 := by simp [R,top,min_eq_right hτ.le]
    have ha' (z : I → ℝ) : |f z - R hk τ z| ≤ τ/8 := by
      have hh : (Fintype.card I : ℝ)/s ≤ exp L := by
        rw [div_le_iff₀ hs0]
        exact hd.trans (le_mul_of_one_le_right (exp_pos _).le hs)
      have hj : log ((Fintype.card I:ℝ)/s) ≤ L := by
        have hk' : 0 < (Fintype.card I:ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card I)
        exact (Real.log_le_iff_le_exp (by positivity)).mpr hh
      refine (h6 z).trans ((mul_le_mul_of_nonneg_left
        (show 1+log ((Fintype.card I:ℝ)/s) ≤ 2*L by linarith) hρ.le).trans_eq ?_)
      unfold ρ;field_simp;ring
    rw [div_mul_eq_mul_div,le_div_iff₀ hτ]
    linarith [(abs_le.mp (ha' w)).1,(abs_le.mp (ha' 0)).2]
  · intro w
    simp only [G,abs_mul,abs_of_pos hc,← mul_sum]
    exact mul_le_of_le_one_right hc.le (h1 w)
  · intro w
    refine (size_scale_bound (G w) (g w) hc.le
      (fun i => by simp [G,abs_mul,abs_of_pos hc])).trans ?_
    exact (mul_le_mul_of_nonneg_left (h2 w) hc.le).trans_eq (by ring)
  · intro w v
    refine (size_scale_bound (G (w+v) - G w) (g (w+v)-g w) hc.le
      (fun i => by simp [G,← mul_sub,abs_mul,abs_of_pos hc])).trans ?_
    refine (mul_le_mul_of_nonneg_left (h3 w v) hc.le).trans_eq ?_
    unfold ρ;field_simp;ring
  intro w v t
  have ht := ((hasDerivAt_id' t).smul_const v).const_add w
  have hd' : HasDerivAt (fun u : ℝ => w+u • v) v t := by simpa using! ht
  have he := ((ha _).hasFDerivAt.comp_hasDerivAt t hd').sub_const (f 0)
  simpa only [Function.comp_def,hg,G,dot,mul_sum,mul_assoc] using! he.const_mul (8/τ)

end SharpMetricCotype.Gaussian
