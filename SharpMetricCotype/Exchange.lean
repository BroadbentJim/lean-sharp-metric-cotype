module

public import SharpMetricCotype.Transport

@[expose] public section
noncomputable section
namespace SharpMetricCotype
open MeasureTheory ProbabilityTheory Finset Enflo
open scoped ENNReal BigOperators
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {k n m d s : ℕ} {q C : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]

def restrictBlock (i : Fin k) (d : ℕ) (ε : Cube (k*d)) : Cube d :=
  fun j => ε (finProdFinEquiv (i,j))

def patchBlock (i : Fin k) (ε : Cube (k*d)) (η : Cube d) : Cube (k*d) :=
  fun j => if (finProdFinEquiv.symm j).1 = i then η (finProdFinEquiv.symm j).2 else ε j

theorem patch_at (i a : Fin k) (ε : Cube (k*d)) (η : Cube d) (j : Fin d) :
    patchBlock i ε η (finProdFinEquiv (a,j)) =
      if a = i then η j else ε (finProdFinEquiv (a,j)) := by
  simp [patchBlock]

def exchange (i : Fin k) (d : ℕ) : Equiv.Perm (Cube (k*d) × Cube d) :=
  let F := fun w : Cube (k*d) × Cube d => (patchBlock i w.1 w.2, restrictBlock i d w.1)
  have he : Function.Involutive F := by
    intro w
    apply Prod.ext
    · funext l
      obtain ⟨⟨a,j⟩,rfl⟩ := (finProdFinEquiv (m := k) (n := d)).surjective l
      by_cases h : a = i <;> simp [F,patch_at,h,restrictBlock]
    · funext j
      simp [F,restrictBlock,patch_at]
  ⟨F,F,he,he⟩

variable [NeZero m]

theorem independent_block [CompleteSpace X] (hq : 1 ≤ q) {i : Fin k} (f : Torus (k*d) m → X)
    {y : Samples q (k*d) m X} (hy : (sampleFlow k d m hq).hull (basePoint q f) i y)
    (ε : Cube (k*d)) (η : Cube d) (x : Torus (k*d) m) :
    y (patchBlock i ε η,x) = y (ε,x) := by
  let L : Samples q (k*d) m X →L[ℝ] X :=
    (PiLp.proj (ENNReal.ofReal q) (fun _ : Sample (k*d) m => X) (𝕜 := ℝ) (patchBlock i ε η,x)) -
      (PiLp.proj (ENNReal.ofReal q) (fun _ : Sample (k*d) m => X) (𝕜 := ℝ) (ε,x))
  suffices ‖L y‖ ≤ 0 from sub_eq_zero.mp (norm_le_zero_iff.mp this)
  apply hy L 0
  intro a ha
  have he : displacement m (liftLat d a) (patchBlock i ε η) =
      displacement m (liftLat d a) ε := by
    funext j
    by_cases hj : (finProdFinEquiv.symm j).1 = i
    · simp only [displacement,liftLat,hj,ha]; simp
    · simp only [displacement,patchBlock,hj,↓reduceIte]
  change ‖f (x + displacement m (liftLat d a) (patchBlock i ε η)) -
    f (x + displacement m (liftLat d a) ε)‖ ≤ 0
  simp [he]

omit [NeZero m] in
theorem stride_disp (i : Fin k) (he : 2 ∣ s) (ε : Cube (k*d)) :
    displacement (m*s) (liftLat d (spike i (↑(s/2 : ℕ)))) ε =
      block m s i d (step m (restrictBlock i d ε)) := by
  have ht : 2*(s/2) = s := by omega
  have hc : (2 : ZMod (m*s)) * ↑(s/2 : ℕ) = ↑s := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using congrArg (fun r : ℕ => (r : ZMod (m*s))) ht
  have hc' : (2 : ZMod (m*s)) * ↑((s:ℤ)/2) = ↑s := by
    have hq : (s:ℤ)/2 = ↑(s/2 : ℕ) := by omega
    rw [hq,Int.cast_natCast]; exact hc
  have h1 : stride m s 1 = (s : ZMod (m*s)) := by simpa using (stride_nat (m := m) (s := s) 1)
  funext l
  obtain ⟨⟨a,j⟩,rfl⟩ := (finProdFinEquiv (m := k) (n := d)).surjective l
  rw [block_apply]
  by_cases hh : a = i
  · subst a
    cases h : ε (finProdFinEquiv (i,j)) <;>
      simp [displacement,liftLat,spike,hc',h1,step,restrictBlock,h]
  · simp [displacement,liftLat,spike,hh]

def avgX {ι : Type} [Fintype ι] (u : ι → X) : X :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i, u i

theorem avgX_sub {ι : Type} [Fintype ι] (u v : ι → X) :
    avgX u - avgX v = avgX (fun i => u i - v i) := by
  simp [avgX,sum_sub_distrib,smul_sub]

theorem avgX_const {ι : Type} [Fintype ι] [Nonempty ι] (x : X) :
    avgX (fun _ : ι => x) = x := by
  simp only [avgX,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    inv_mul_cancel₀ (by positivity : (Fintype.card ι : ℝ) ≠ 0), one_smul]

omit [Fact (1 ≤ ENNReal.ofReal q)] in
theorem avgX_bound {ι : Type} [Fintype ι] [Nonempty ι] (hq : 1 ≤ q) (u : ι → X) :
    ‖avgX u‖ ^ q ≤ 𝔼 i, ‖u i‖^q := by
  have hh : 0 < (Fintype.card ι : ℝ) := by positivity
  have hw := Real.rpow_sum_le_const_mul_sum_rpow univ (fun i => ‖u i‖) hq
  simp only [abs_norm,card_univ] at hw
  rw [avgX,norm_smul,Real.norm_of_nonneg (by positivity),Real.mul_rpow (by positivity) (by positivity),
    expect_eq_sum_div_card,card_univ,Real.inv_rpow hh.le]
  refine (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow (norm_nonneg _) (norm_sum_le _ _) (by linarith : 0 ≤ q)).trans hw)
    (by positivity : 0 ≤ ((Fintype.card ι : ℝ)^q)⁻¹)).trans ?_
  rw [Real.rpow_sub_one hh.ne']
  exact le_of_eq (by field_simp)

end SharpMetricCotype
