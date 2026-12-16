import SharpMetricCotype.Price.Smooth
import SharpMetricCotype.Extract

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

variable {X : Type*} [NormedAddCommGroup X] {a p k d m n s : ℕ}
    [NeZero m] {q C : ℝ}

theorem normalize (hq : 0 < q) (f : Torus n m → X) {L : ℝ} (hL : 0 ≤ L) :
    (L*height q f)^q / (Fintype.card (Sample n m):ℝ) = L^q * short q f := by
  have := short_nonneg q f
  unfold height
  rw [Real.mul_rpow hL (by positivity),← Real.rpow_mul (by positivity),
    one_div_mul_cancel hq.ne',Real.rpow_one]
  field_simp

def loss (C : ℝ) (p k s : ℕ) :=
  C * (((p:ℝ)+1)/p + 2*Real.sqrt (((p:ℝ)+1)*k)/s)

variable [NormedSpace ℝ X] [CompleteSpace X] [NeZero s]

theorem smoothing (hq : 1 ≤ q) (hp : 0 < p) (hs : 4 ∣ s)
    (hC : 0 ≤ C) (hc : HasCotype X q C) (f : Torus (k*d) (m*s) → X) :
    ∃ g : Fin k → Torus (k*d) (m*s) → X,
      (∀ i, err q f (g i) ≤ ((s:ℝ)/2)^q * short q f) ∧
      (∑ i, 𝔼 ε : Cube d, cost q (g i) (block m s i d (step m ε))) ≤
        (loss C p k s * s)^q * short q f := by
  have hq' : 0 < q := by linarith
  let _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using (ENNReal.ofReal_le_ofReal hq)⟩
  obtain ⟨a,rfl⟩ := hs
  have ha : 0 < a := Nat.pos_of_mul_pos_left (NeZero.pos (4*a))
  let _ : NeZero a := ⟨ha.ne'⟩
  let T := sampleFlow (X:=X) k d (m*(4*a)) hq
  let x := basePoint q f
  let y := Face.smooth a p T x
  have hl : LipLat (T.path x) (2 * height q f) := sharpSample hq f
  have hK : 0 ≤ 2 * height q f := by
    have := short_nonneg q f
    unfold height
    positivity

  refine ⟨fun i => forget (y i), ?_, ?_⟩
  · intro i
    refine (forget_err hq f (y i)).trans ?_
    rw [← normalize hq' f (by positivity : 0 ≤ ((↑(4*a):ℝ)/2))]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.rpow_le_rpow (norm_nonneg _) _ hq'.le
    refine (Face.smooth_dist (a:=a) (p:=p) T x i hl).trans_eq ?_
    push_cast
    ring
  · have he : 2 ∣ 4*a := dvd_mul_of_dvd_left (by decide) _
    have hi (i : Fin k) := forget_steps hq he i f
      (show T.hull x i (y i) from Face.smooth_mem T x i)
    refine (sum_le_sum (s:=univ) (fun i _ => hi i)).trans ?_
    rw [← sum_div,show 4*a/2 = 2*a by omega,Nat.cast_mul,Nat.cast_ofNat]
    have hL : 0 ≤ loss C p k (4*a) * (↑(4*a):ℝ) := by unfold loss; positivity
    rw [← normalize hq' f hL]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine (Face.stride_total (a:=a) T x hp hK hl hq'.le hC (sample_type hq hC hc)).trans_eq ?_
    congr 1
    unfold loss
    push_cast
    field_simp; ring

end SharpMetricCotype.Price
