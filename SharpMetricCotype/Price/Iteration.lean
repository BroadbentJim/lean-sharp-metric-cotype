import SharpMetricCotype.Price.Schedule
import SharpMetricCotype.Price.Definitions

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

variable {q C R D Γ : ℝ} {p t T j h m H : ℕ}

def rate (C : ℝ) (t T : ℕ) := C * (((t:ℝ)+1)/t + 2*Real.sqrt ((t:ℝ)+1)/T)

lemma loss_eq (C : ℝ) (t T : ℕ) (hH : 0 < H) :
    loss C t (H^2) (T*H) = rate C t T := by
  unfold loss rate
  push_cast
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity : 0 ≤ (H:ℝ))]
  field_simp

theorem reserve {z : ℝ} [NeZero m] (hT : 0 < T)
    (hD : (1:ℝ)+1/T ≤ D)
    (hz : z * (T:ℝ)^j ≤ 5/4*m)
    (hg : Γ * (T:ℝ)^j + 5/4 ≤ 2*D^j*T^j) :
    (D*Γ + z/m) * (T:ℝ)^(j+1) + 5/4 ≤ 2*D^(j+1)*T^(j+1) := by
  have ht : (0:ℝ) < T := by positivity
  have hd : 1 ≤ D := (le_add_of_nonneg_right (by positivity)).trans hD
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  have hw : z/m*(T:ℝ)^j ≤ 5/4 := by rw [div_mul_eq_mul_div,div_le_iff₀ hm]; exact hz
  have h0 : 1 ≤ (D-1)*T := (div_le_iff₀ ht).mp (by linarith)
  rw [pow_succ,pow_succ]
  linarith only [h0,mul_le_mul_of_nonneg_right hw ht.le,
    mul_le_mul_of_nonneg_right hg (show 0 ≤ D*T by positivity)]

def common (q C Γ : ℝ) (n m : ℕ) [NeZero m] : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    Endpoint.First X q C → Admissible X q n m (Γ^q)

theorem iterate {N : ℝ} (hq : 2 ≤ q) (hC : 1 ≤ C) (hR : 1 ≤ R) (hN : 1 ≤ N)
    (ht : 0 < t) (hT : 0 < T) (hD : 1+1/(T:ℝ) ≤ D) (hr : rate C t T ≤ D) (p : ℕ) :
    ∃ (j h m : ℕ) (_ : NeZero m) (Γ : ℝ), j ≤ p ∧ 0 < h ∧ 4 ∣ m ∧
      m = 4 * ⌈R⌉₊ * T^j * h ∧ (h:ℝ) ≤ 5*N ∧ min N (R ^ growth q p) ≤ h ∧
      0 ≤ Γ ∧ Γ * (T:ℝ)^j + 5/4 ≤ 2*D^j*T^j ∧ common q C Γ (h^2) m := by
  have hc : 0 ≤ C := by linarith
  have hd : 1 ≤ D := (le_add_of_nonneg_right (by positivity)).trans hD
  have hq' : 0 < q := by linarith
  induction p with
  | zero =>
    have hm : 0 < 4*⌈R⌉₊ := by positivity
    let _ : NeZero (4*⌈R⌉₊) := ⟨hm.ne'⟩
    refine ⟨0,1,4*⌈R⌉₊,inferInstance,1/2,le_rfl,one_pos,dvd_mul_right _ _,by simp,
      by push_cast; linarith,?_,by norm_num,by norm_num,?_⟩
    · simp [growth,hN]
    · intro X _ _ _ _
      rw [one_pow]
      exact half_base (by linarith) (dvd_mul_of_dvd_left (by decide) _)
  | succ p ih =>
    obtain ⟨j,h,m,hm,Γ,hj,hh,hm4,he,hb,hg,hΓ,hres,hcom⟩ := ih
    by_cases hdone : N ≤ h
    · exact ⟨j,h,m,hm,Γ,by omega,hh,hm4,he,hb,(min_le_left _ _).trans hdone,hΓ,hres,hcom⟩
    have hg' := (min_le_iff.mp hg).resolve_left hdone
    obtain ⟨H,hH,hH4,h1,h2,h3⟩ := choose_step hR hh (lt_of_not_ge hdone) hq hg'
    let _ : NeZero (T*H) := ⟨(mul_pos hT hH).ne'⟩
    let z := (↑(H^2*h^2):ℝ)^(1/q)
    have hz : z*(T:ℝ)^j ≤ 5/4*m := by
      refine (mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (T:ℝ)^j)).trans ?_
      rw [he]
      push_cast
      linarith only [mul_le_mul_of_nonneg_right (Nat.le_ceil R)
        (by positivity : 0 ≤ (T:ℝ)^j*h)]

    refine ⟨j+1,H*h,m*(T*H),inferInstance,D*Γ+z/m,by omega,mul_pos hH hh,
      dvd_mul_of_dvd_left hm4 _,?_,h1,h2,by unfold z; positivity,reserve hT hD hz hres,?_⟩
    · rw [he,pow_succ]; ring
    intro X _ _ _ hx
    rw [mul_pow]
    have hu := block_step (k:=H^2) (s:=T*H) (by linarith : 1 ≤ q)
      (dvd_trans (by decide : 2 ∣ 4) hm4) (dvd_mul_of_dvd_right hH4 _) ht hc
      (hx.cotype hq hc) hΓ (hcom X hx)
    rw [loss_eq C t T hH] at hu
    have hr0 : 0 ≤ rate C t T := by unfold rate; positivity
    exact weaken hq' (by positivity) hu
      (add_le_add_left (mul_le_mul_of_nonneg_right hr hΓ) _)

end SharpMetricCotype.Price
