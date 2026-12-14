module

public import SharpMetricCotype.Extract

@[expose] public section
noncomputable section
namespace SharpMetricCotype
open MeasureTheory ProbabilityTheory Finset Enflo
open scoped ENNReal BigOperators
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {k n m d s : ℕ} {q C : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]

variable [NeZero m] [CompleteSpace X] {p t : ℕ}

omit [NormedSpace ℝ X] [Fact (1 ≤ ENNReal.ofReal q)] [CompleteSpace X] in
theorem orbit_power (hq : 2 ≤ q) (f : Torus n m → X) :
    orbitConstant q f ^ q =
      (Fintype.card (Sample n m) : ℝ) * (3^q * 2 * short q f) := by
  have hs := short_nonneg q f
  have hp : 0 < q := by linarith
  rw [orbitConstant,← Real.rpow_mul (by positivity),one_div_mul_cancel hp.ne',Real.rpow_one]
  ring

theorem final_norm {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : Flow k Y) (i : Fin k) (y : Y) {D : ℝ} (hd : 0 ≤ D) (ht : 1 ≤ t)
    (hm : T.modulus t (width p t) i y D) :
    ‖T.tr (spike i (↑(jump p t / 2 : ℕ))) y - y‖ ≤ (2*t : ℝ)*D := by
  have ht' : 0 < t := ht
  have hw : 0 < (width p t : ℝ) := by unfold width; positivity
  apply le_of_mul_le_mul_right _ hw
  refine (hm _).trans ?_
  rw [Int.cast_natCast,abs_of_nonneg (by positivity)]
  have he : (↑(jump p t / 2 : ℕ) : ℝ) ≤ (width p t : ℝ)*t := by
    rw [← Nat.cast_mul]
    exact_mod_cast Nat.div_le_self (jump p t) 2
  linarith only [mul_le_mul_of_nonneg_right he hd]

def smoothCost (p : ℕ) (q C : ℝ) :=
  1 + (margin p)^q * (3^q * 2) + 2^q * budget q C p * (3^q * 2)

theorem smoothCost_bound (p : ℕ) (hC : 0 ≤ C) (q : ℝ) :
    1 ≤ smoothCost p q C ∧
    margin p ^ q * (3^q * 2) ≤ smoothCost p q C ∧
    2^q * budget q C p * (3^q * 2) ≤ smoothCost p q C := by
  have hm := margin_nn p
  have hb := budget_nn q C hC p
  have h1 : 0 ≤ margin p ^ q * (3^q * 2) := by positivity
  have h2 : 0 ≤ 2^q * budget q C p * (3^q * 2) := by positivity
  unfold smoothCost
  exact ⟨by linarith,by linarith,by linarith⟩

theorem smooth_blocks (hq : 2 ≤ q) (hC : 0 ≤ C) (hc : HasCotype X q C)
    (hp : 0 < p) (ht : 2 ≤ t) (he : 2 ∣ t) (hd : blocks p t*d ≤ m^2)
    [NeZero (jump p t)] (f : Torus (blocks p t*d) (m*jump p t) → X) :
    ∃ g, BlockBounds q (smoothCost p q C) (blocks p t) d m (jump p t) f g := by
  have hq' : 1 ≤ q := by linarith
  have hq0 : 0 ≤ q := by linarith
  have ht' : 1 ≤ t := by omega
  let T : Flow (blocks p t) (Samples q (blocks p t*d) (m*jump p t) X) :=
    sampleFlow _ _ _ hq'
  let K := orbitConstant q f
  let N : ℝ := Fintype.card (Sample (blocks p t*d) (m*jump p t))
  have hN : 0 < N := by unfold N; positivity
  have hs := short_nonneg q f
  have hK : 0 ≤ K := by unfold K orbitConstant; positivity
  have hk : K^q = N * (3^q * 2 * short q f) := orbit_power hq f
  obtain ⟨y,D,hy,ha,hD,hm,hb⟩ := build_flow T (basePoint q f) hp ht' hq hC
    (sample_type hq' hC hc) hK (sample_lip hq' f) p le_rfl
  obtain ⟨h1,h2,h3⟩ := smoothCost_bound p hC q
  have hm0 := margin_nn p
  refine ⟨fun i => forget (y i),?_,?_⟩
  · apply approx_sum hq (by linarith) hd
    intro i
    have ha' : ‖y i - basePoint q f‖ ≤ margin p * (jump p t : ℝ) * K := by
      refine (ha i).trans ?_
      unfold margin
      exact le_of_eq (by ring)
    refine (forget_err hq' f (y i)).trans ?_
    apply (div_le_iff₀ hN).mpr
    refine (Real.rpow_le_rpow (norm_nonneg _) ha' hq0).trans ?_
    rw [Real.mul_rpow (by positivity) hK, Real.mul_rpow hm0 (by positivity), hk]
    have hh := mul_le_mul_of_nonneg_right h2 (by positivity :
      0 ≤ (jump p t : ℝ)^q * short q f * N)
    linarith only [hh]
  · have hstep (i : Fin (blocks p t)) :
        (𝔼 ε : Cube d, cost q (forget (y i)) (block m (jump p t) i d (step m ε))) ≤
          (2*(t:ℝ))^q * (D i)^q / N := by
      refine (forget_steps hq' (even_jump p he) i f (hy i)).trans ?_
      apply div_le_div_of_nonneg_right _ hN.le
      rw [← Real.mul_rpow (by positivity) (hD i)]
      exact Real.rpow_le_rpow (norm_nonneg _) (final_norm T i (y i) (hD i) ht' (hm i)) hq0
    refine (sum_le_sum (fun i _ => hstep i)).trans ?_
    rw [← sum_div,← mul_sum,div_le_iff₀ hN]
    refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (2*(t:ℝ))^q)).trans ?_
    rw [hk, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity : 0 ≤ (t:ℝ))]
    have hj : (jump p t : ℝ)^q = (width p t : ℝ)^q * (t:ℝ)^q := by
      rw [jump, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
    rw [hj]
    have hh := mul_le_mul_of_nonneg_right h3 (by positivity :
      0 ≤ (width p t : ℝ)^q * (t:ℝ)^q * short q f * N)
    linarith only [hh]

omit [Fact (1 ≤ ENNReal.ofReal q)] in
theorem smoothing (hq : 2 ≤ q) (hC : 0 ≤ C) (hc : HasCotype X q C)
    (p : ℕ) (hp : 0 < p) : Smoothing X q p (smoothCost p q C) := by
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨by
    simpa using ENNReal.ofReal_le_ofReal (by linarith : (1:ℝ) ≤ q)⟩
  intro t ht he j hj instM instS f
  exact smooth_blocks hq hC hc hp ht he (dimension_le_sq p t j (by omega)) f

omit [Fact (1 ≤ ENNReal.ofReal q)] in
/-- The sign-step metric cotype inequality on a side of order at most
n^(1/2+δ) for every real Banach space of Rademacher cotype q. -/
theorem upper {δ : ℝ} (hq : 2 ≤ q) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hc : HasCotype X q C) : Upper X q δ := by
  apply upper_of_smoothing hq hδ
  intro p hp
  exact ⟨smoothCost p q C,(smoothCost_bound p hC q).1,smoothing hq hC hc p hp⟩

end SharpMetricCotype
