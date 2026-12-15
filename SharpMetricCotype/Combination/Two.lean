import SharpMetricCotype.Endpoint.Rate

/-! At two, allow every discount strictly between zero and one. -/
noncomputable section
open Finset Enflo Real
open scoped BigOperators
namespace SharpMetricCotype.Transport
open Endpoint Lower

variable {η r L : ℝ} {T : ℕ}

lemma cost_le : liftCost ≤ 7/4 := by
  have h : liftCost ^ 2 = exp 1 := by
    rw [liftCost,sq,← exp_add];norm_num
  nlinarith [exp_one_lt_d9]

theorem twoPiece {n m : ℕ} [NeZero m]
    (F : ℕ → Tests (Torus n m)) (hη : 0 < η) (hr : 0 < r) (hr' : r < 1)
    (hL : 0 ≤ L) (hlift : ∀ j < T, TwoLift (F j) (F (j+1)) η)
    (far : ∀ x j, ∃ f, (F 0).ok f ∧ 1 ≤ f x - f (x + axis m j))
    (near : ∀ x u j, j < T → ∀ f, (F j).ok f →
      f (x + ternary m u) - f x ≤ L) :
    Nonempty (Piece n m 2 (2/r) ((202*(η+r^T) + L)/(1-r))) := by
  let w := 100 * (η + r^T)/(1-r)
  let N := fun j => (F j).gauge
  have hh : Seminorms N := ⟨fun i => (F i).nonneg, fun i => (F i).add, fun i => (F i).smul⟩
  have hd : 0 < 1-r := by linarith
  have hw : 0 < w := by unfold w; positivity
  have hc := liftCost_pos
  have hr1 : r < 1 := by linarith
  refine build_piece (T := T) N hh hw hr 1 zero_le_one ?_ ?_ ?_
  · intro k v
    refine hierarchy (d := 0) N le_rfl hr hr1 hw.le hc.le zero_le_one
      (show 0 ≤ 6*η*liftCost by positivity) (by positivity) (by positivity) hh.nn ?_
      ?_ ?_ ?_ v
    · intro μ; rw [one_mul]; exact (F T).upper _
    · have ha : liftCost * (w + r^T * 1) + 6*η*liftCost/(1-r) ≤ 2*w := by
        unfold w
        field_simp
        have hp : 0 < r^T := by positivity
        linarith only [hη,hp,mul_le_mul_of_nonneg_right cost_le hη.le, mul_le_mul_of_nonneg_right cost_le hp.le,
          show 0 < liftCost*r^T*r by positivity]
      exact ha.trans (mul_le_mul_of_nonneg_right (le_div_self (by norm_num) hr hr'.le) hw.le)
    · rw [zero_div, add_zero]
      exact div_le_div_of_nonneg_right (by linarith [cost_le]) hr.le
    intro t ht hts μ i hi
    simpa only [zero_mul,add_zero] using combine_two (by positivity : 0 < 6*η) ht μ
      (hlift i hi k t ht hts)
  · intro x j
    obtain ⟨f,hf,h1⟩ := far x j
    have h : 1 ≤ N 0 (delta (x+axis m j) - delta x) := by
      apply le_trans _ ((F 0).delta_ge ((F 0).neg hf))
      simp only [Pi.neg_apply]
      linarith
    rw [one_mul]
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hw.le (tv_nn _)))
    refine le_trans ?_ (one_level hr.le (Nat.zero_le T) (fun i => hh.nn i _))
    simpa using h
  intro x u
  let ν := delta (x+ternary m u) - delta x
  have hv : tv ν ≤ 2 := tv_delta _ _
  have ht : N T ν ≤ 2 := ((F T).upper ν).trans hv
  have hs : ∑ j ∈ range T, r^j * N j ν ≤ 1/(1-r) * L := by
    calc
      _ ≤ ∑ j ∈ range T, r^j * L := by
        refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr.le j)
        exact (F j).delta_le (near x u j (mem_range.mp hj))
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (geom hr hr1 _) hL
  rw [one_mul]
  change w * tv ν + (∑ i ∈ range (T+1), r^i * N i ν) ≤ _
  rw [sum_range_succ]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hv hw.le)
    (add_le_add hs (mul_le_mul_of_nonneg_left ht (pow_nonneg hr.le _)))) ?_
  unfold w
  field_simp
  nlinarith [show 0 < r^T*r by positivity]


open Endpoint.Square Endpoint.Observation
variable {w : ℝ} {n b : ℕ} [NeZero (4*b)]

theorem finiteTwo (hn : (n:ℝ) ≤ (b:ℝ)^2) (hw : 1 ≤ w)
    (hr : 0 < r) (hr' : r < 1) (hfit : 0 < T → growth w ^ (2^T : ℕ) ≤ (b:ℝ)) :
    Nonempty (Piece n (4*b) 2 (2/r) ((202*(1/w+r^T) + 6/w)/(1-r))) := by
  have hw0 : 0 < w := by linarith
  have hb' := NeZero.pos (4*b)
  have hb : 1 ≤ (b:ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have hb0 : 0 < (b:ℝ) := by linarith
  let k := ⌈b*w⌉₊
  have hk1 : b*w ≤ (k:ℝ) := Nat.le_ceil _
  have hk2 : (k:ℝ) ≤ 2*b*w := by
    unfold k
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ b*w),one_le_mul_of_one_le_of_one_le hb hw]
  have hk : 0 < k := by exact_mod_cast (show (0:ℝ) < k by nlinarith)
  let P := box n b
  let p : Torus n (4*b) → Grid n b := code
  let B := Lattice.kernel hk (fun x => P.z (p x))
  let F := fun j => B.tests p P.d (slope w j / b)
  refine twoPiece F (by positivity) hr hr' (by positivity) ?_ ?_ ?_
  · intro j hj
    have hH := slope_ge hw j
    obtain ⟨l,s,R,τ,hl,hR,hR',ht,hr₀,hs,he⟩ :=
      smoothing_params hw hH hk hk2 (slope_fit hw (hfit (by omega : 0 < T)) j hj)
    unfold F
    rw [slope_step]
    exact P.lift p hk hl (by positivity) hR hR' ht hr₀ hs
      (by unfold growth;positivity) (by positivity) he
  · intro x j
    unfold F
    rw [show slope w 0 = 1 by simp [Square.slope]]
    exact reader B x j

  intro x u j hj f hf
  let y := x + ternary (4*b) u
  have hH := slope_ge hw j
  have hS : size (B.root y - B.root x) ≤ 5/w := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (Lattice.kernel_dist hk (fun x => P.z (p x)) y x).trans ?_
    refine (mul_le_mul_of_nonneg_left (disp_short x u)
      (by positivity : 0 ≤ 10/(k:ℝ)^2)).trans ?_
    calc
      _ ≤ 10/(b*w)^2 * (2*(b:ℝ)^2) := by gcongr
      _ ≤ _ := by field_simp;norm_num
  have hM : slope w j / b ≤ 1/w := by
    rw [div_le_div_iff₀ hb0 hw0]
    nlinarith [slope_fit hw (hfit (by omega : 0 < T)) j hj,mul_pos hw0 (zero_lt_one.trans_le hH)]
  refine (B.short (M := slope w j / b) (p := p) (d := P.d) (by positivity) hf y x
      dist_nonneg).trans ?_
  exact (add_le_add hS (mul_le_mul hM (Square.short x u) dist_nonneg (by positivity))).trans_eq (by ring)


variable {β : ℝ}
lemma two (hβ : 0 < β) (hn : 0 < n) (hx : 0 < log n) (hl : 1 ≤ log (log n)) :
    let γ := β
    Nonempty (Piece n (side n) 2 (2*2^γ)
      (edge 2 (price γ/(1-((2:ℝ)^γ)⁻¹)) ((log (log n)/log n)^β) n)) := by
  intro γ
  have hg : β ≤ γ := le_rfl
  have hγ := hβ.trans_le hg
  let b := ⌈sqrt n⌉₊
  have hb : sqrt n ≤ (b:ℝ) := Nat.le_ceil _
  let : NeZero (4*b) := ⟨(side_pos hn).ne'⟩
  have hs : (n:ℝ) ≤ (b:ℝ)^2 := by
    simpa only [Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ))] using
      pow_le_pow_left₀ (sqrt_nonneg _) hb 2
  obtain ⟨T,hT,hfit⟩ := time_choice hγ hx hl
  let w := (log n / log (log n))^γ
  have h1 : 0 < log (log n) := by linarith
  have hw : 1 ≤ w :=
    Real.one_le_rpow ((one_le_div h1).mpr (by linarith [log_le_sub_one_of_pos hx])) hγ.le
  have hf (ht : 0 < T) : growth w ^ (2^T : ℕ) ≤ (b:ℝ) := by
    refine le_trans ?_ hb
    rw [← Real.log_le_log_iff (by unfold growth; positivity) (by positivity),
      Real.log_pow,Real.log_sqrt (by positivity)]
    push_cast
    exact hfit ht
  obtain ⟨P⟩ := finiteTwo hs hw (by positivity) (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hγ)) hf
  have hh : (2:ℝ) / (2^γ)⁻¹ = (2:ℝ)*2^γ := by rw [div_inv_eq_mul]
  rw [← hh]
  refine ⟨{ X := P.X, cot := P.cot, f := P.f, lengths := ⟨P.lengths.far,?_⟩ }⟩
  intro x u
  refine (P.lengths.near x u).trans ?_
  simp only [Endpoint.edge,div_self (by norm_num : (2:ℝ) ≠ 0),sub_self,neg_zero,
    Real.rpow_zero,mul_one,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr
    (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hγ)).le)
  have hr := price_bound hβ hg hx hl hT
  change 202*(1/w + ((2:ℝ)^γ)⁻¹ ^ T) + 6/w ≤ _
  dsimp only at hr
  unfold w
  linarith [show 0 < 6/((log n/log (log n))^γ) by positivity]


end SharpMetricCotype.Transport
