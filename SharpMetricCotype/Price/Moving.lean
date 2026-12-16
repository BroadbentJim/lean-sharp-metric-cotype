import SharpMetricCotype.Price.Results

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Real
namespace Moving

def base (C : ℝ) := (2+2*sqrt 2)*C

lemma base_ge {C : ℝ} (hc : 1 ≤ C) : 2 ≤ base C := by
  unfold base
  nlinarith [Real.sqrt_nonneg (2:ℝ)]

def goal (R B : ℝ) (p : ℕ) :=
  exp (p*log R + (p:ℝ)*(p-1)/2*log B)

lemma next {R B : ℝ} (hR : 1 ≤ R) (hB : 2 ≤ B) (p : ℕ) :
    goal R B (p+1) = R*B^p * goal R B p := by
  unfold goal
  rw [show R*B^p = exp (log R + p*log B) by
    rw [exp_add,← log_pow,exp_log (by positivity),exp_log (by positivity)],← exp_add]
  push_cast
  congr 1
  ring

theorem iterate {C R N : ℝ} (hC : 1 ≤ C) (hR : 1 ≤ R) (hN : 1 ≤ N) (p : ℕ) :
    ∃ (h m : ℕ) (_ : NeZero m) (Γ : ℝ), 0 < h ∧ 4 ∣ m ∧
      m = 4 * ⌈R⌉₊ * h ∧ (h:ℝ) ≤ 5*N ∧ min N (goal R (base C) p) ≤ h ∧
      0 ≤ Γ ∧ Γ ≤ (p+1:ℝ)*base C^p ∧ common 2 C Γ (h^2) m := by
  have hc : 0 ≤ C := by linarith
  have hd := base_ge hC
  have hd' : 1 ≤ base C := by linarith
  induction p with
  | zero =>
    have hm : 0 < 4*⌈R⌉₊ := by positivity
    let _ : NeZero (4*⌈R⌉₊) := ⟨hm.ne'⟩
    refine ⟨1,4*⌈R⌉₊,inferInstance,1/2,one_pos,dvd_mul_right _ _,by simp,
      by push_cast; linarith,?_,by norm_num,by norm_num,?_⟩
    · simp [goal,hN]
    · intro X _ _ _ _
      rw [one_pow]
      exact half_base (by norm_num) (dvd_mul_of_dvd_left (by decide) _)
  | succ p ih =>
    obtain ⟨h,m,hm,Γ,hh,hm4,he,hb,hg,hΓ,hres,hcom⟩ := ih
    by_cases hdone : N ≤ h
    · refine ⟨h,m,hm,Γ,hh,hm4,he,hb,(min_le_left _ _).trans hdone,hΓ,hres.trans ?_,hcom⟩
      exact mul_le_mul (by push_cast; linarith) (pow_le_pow_right₀ hd' (Nat.le_succ _))
        (by positivity) (by positivity)
    have hg' := (min_le_iff.mp hg).resolve_left hdone
    have hA := one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ hd' (n:=p))
    obtain ⟨H,hH,hH4,h1,h2,h3⟩ := choose_raw hA hh (lt_of_not_ge hdone) (le_refl (2:ℝ))
    let _ : NeZero H := ⟨hH.ne'⟩
    let z := (↑(H^2*h^2):ℝ)^(1/(2:ℝ))
    have hz : z/m ≤ base C^(p+1) := by
      have hm' : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
      rw [div_le_iff₀ hm']
      refine h3.trans ?_
      rw [he,pow_succ]
      push_cast
      have hw : 5*R ≤ base C*(4*⌈R⌉₊) := by
        nlinarith [Nat.le_ceil R, Nat.cast_nonneg (α:=ℝ) ⌈R⌉₊]
      linarith only [mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ base C^p*h)]
    refine ⟨H*h,m*H,inferInstance,base C*Γ+z/m,mul_pos hH hh,dvd_mul_of_dvd_left hm4 _,
      by rw [he]; ring,h1,?_,by positivity,?_,?_⟩
    · rw [next hR hd]
      rw [div_self (by norm_num : (2:ℝ) ≠ 0),Real.rpow_one] at h2
      exact le_trans (min_le_min le_rfl (mul_le_mul_of_nonneg_left hg' (by positivity))) h2
    · push_cast
      rw [pow_succ] at hz ⊢
      linarith only [hz,mul_le_mul_of_nonneg_left hres (show 0 ≤ base C by positivity)]
    intro X _ _ _ hx
    rw [mul_pow]
    have hu := block_step (k:=H^2) (s:=H) (by norm_num : 1 ≤ (2:ℝ))
      (dvd_trans (by decide : 2 ∣ 4) hm4) hH4 one_pos hc (hx.cotype le_rfl hc) hΓ (hcom X hx)
    have he' : loss C 1 (H^2) H = base C := by
      have ht := loss_eq C 1 1 hH
      rw [one_mul] at ht
      rw [ht]
      unfold rate base
      norm_num
      ring
    rw [he'] at hu
    exact hu


variable {M n p : ℕ} [NeZero M] {C : ℝ}

theorem upper (hC : 1 ≤ C) (hn : 0 < n) (hM : 4 ∣ M) (hh : sqrt n ≤ M)
    (hp : log n ≤ 2*p*log (M/sqrt n) + (p:ℝ)*(p-1)*log (base C)) :
    common 2 C (81*(p+1:ℝ)*base C^p) n M := by
  have hm : (0:ℝ) < M := by exact_mod_cast NeZero.pos M
  let R := (M:ℝ)/sqrt n
  have hR : 1 ≤ R := (one_le_div (by positivity)).mpr hh
  have hN := Real.one_le_sqrt.mpr (show (1:ℝ) ≤ n by exact_mod_cast hn)
  obtain ⟨h,m,hm',Γ,_,h4,he,hb,hg,hΓ,hle,hcom⟩ := iterate hC hR hN p
  have ha : sqrt n ≤ goal R (base C) p := by
    rw [goal,← Real.log_le_iff_le_exp (by positivity : 0 < sqrt n),Real.log_sqrt (by positivity)]
    unfold R; linarith
  rw [min_eq_left ha] at hg
  have hg' : n ≤ h^2 := by exact_mod_cast ((Real.sqrt_le_iff).mp hg).2
  have hc : (⌈R⌉₊:ℝ) ≤ 2*R := by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ R)]
  have hmle : (m:ℝ) ≤ 40*M := by
    rw [he]; push_cast
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 4))
      hb (by positivity) (by positivity)).trans_eq ?_
    unfold R; field_simp; ring
  have hr : 1 + 2*m/(M:ℝ) ≤ 81 := by
    rw [← le_sub_iff_add_le',div_le_iff₀ hm]; linarith
  intro X _ _ _ hx
  have h := transfer (by norm_num : 1 ≤ (2:ℝ)) h4 hM hΓ
    ((hcom X hx).pad (by norm_num) hg')
  refine weaken (by norm_num : 0 < (2:ℝ)) (by positivity) h ?_
  exact (mul_le_mul hle hr (by positivity) (hΓ.trans hle)).trans_eq (by ring)

end Moving

end SharpMetricCotype.Price
