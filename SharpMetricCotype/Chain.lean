module

public import SharpMetricCotype.Aggregate

@[expose] public section
noncomputable section
namespace SharpMetricCotype
open MeasureTheory ProbabilityTheory Finset Enflo
open scoped ENNReal BigOperators
universe u
variable {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {k n m : ℕ} {h K A q : ℝ}

open Flow
variable {p t : ℕ} {C : ℝ}

def margin (p : ℕ) := (p:ℝ)*(2+tailC (2*p))

theorem margin_nn (p : ℕ) : 0 ≤ margin p := by
  have hm := tailC_nn (2*p)
  unfold margin
  positivity

theorem build_flow (T : Flow (blocks p t) Y) (x : Y)
    (hp : 0 < p) (ht : 1 ≤ t) (hq : 2 ≤ q) (hC : 0 ≤ C) (hc : MomentType Y q C)
    (hK : 0 ≤ K) (hl : LipLat (T.path x) K) (l : ℕ) (hlp : l ≤ p) :
    ∃ (y : Fin (blocks p t) → Y) (D : Fin (blocks p t) → ℝ),
      (∀ i, T.hull x i (y i)) ∧
      (∀ i, ‖y i - x‖ ≤ (l:ℝ) * (K * ((jump p t : ℝ) * (2+tailC (2*p))))) ∧
      (∀ i, 0 ≤ D i) ∧
      (∀ i, T.modulus t (width l t) i (y i) (D i)) ∧
      ∑ i, (D i)^q ≤ budget q C l * ((width p t : ℝ)^q * K^q) := by
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have hw (j : ℕ) : 1 ≤ (width j t : ℝ) := by
    exact_mod_cast (Nat.one_le_pow _ _ ht : 1 ≤ t^j)
  have hk : (blocks p t : ℝ)*K^q ≤ (width p t : ℝ)^q * K^q := by
    rw [blocks,Nat.cast_pow,← Real.rpow_two]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (hw p) hq) (by positivity)
  induction l with
  | zero =>
    refine ⟨fun _ => x, fun _ => K, ?_, ?_, fun _ => hK, ?_, ?_⟩
    · intro i Z _ _ _ L B hB
      simpa [T.zero] using hB 0 rfl
    · simp
    · intro i a
      have he := hl (spike i a) 0 |(a:ℝ)| (abs_nonneg _) (fun j => by
        by_cases hh : j = i <;> simp [spike,hh])
      simp only [path,T.zero] at he
      simp only [width,pow_zero,Nat.cast_one,mul_one,one_mul]
      rw [mul_comm K] at he
      exact he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hK)
    · simpa [budget] using hk
  | succ l ih =>
    obtain ⟨y,D,hy,ha,hd,hmod,hb⟩ := ih (by omega)
    let h : ℝ := width (l+1) t
    have hh : h = (width l t : ℝ) * t := by simp [h,width,pow_succ]
    have hh' : 1 ≤ h := hw _
    have hh0 : 0 ≤ h := by linarith
    let W := fun i => ‖score h (T.path x) i‖
    refine ⟨fun i => T.avg h (omitAt i) (y i), fun i => nextD h K (D i) (W i),
      fun i => T.stay h (hy i), ?_, ?_, fun i => T.improve ht' (hw l) hh
        (hy i) hl hK (hd i) (hmod i), ?_⟩
    · intro i
      have hk' : (blocks p t : ℝ) = (t:ℝ)^(2*p) := by
        simp [blocks,width,← pow_mul,Nat.mul_comm p 2]
      have hle : h*t ≤ (jump p t : ℝ) := by
        simp only [h,jump,width,Nat.cast_mul,Nat.cast_pow]
        gcongr
      have hu := T.approximation ht' (by omega : 0 < 2*p) hk' hh' (hy i) hl hK
      have htC := tailC_nn (2*p)
      apply (norm_sub_le_norm_sub_add_norm_sub _ (y i) x).trans
      rw [Nat.cast_succ,add_mul,one_mul,add_comm ((l:ℝ)*_)]
      apply add_le_add _ (ha i)
      exact hu.trans (by gcongr)
    · intro i
      have hi := hd i
      have hf := firstMoment_nonneg
      unfold nextD W
      positivity
    · have hs := score_total (G := T.path x) (A := ‖x‖) (fun _ => (T.iso _ _).le)
        hK hl ht hC hq hc (⟨l+1,by omega⟩ : Fin (p+1))
      exact budget_step (W := W) hq hK hd (fun i => norm_nonneg _) hh0 hk hs hb

end SharpMetricCotype
