import SharpMetricCotype.Book.Statement

open scoped BigOperators
open Real Filter
namespace SharpMetricCotype

private lemma remove_iterated_log {x p : ℝ} (hx : 0 < x) (ht : 6 ≤ log x) (hp : 0 < p) :
    (log x / x)^(2*p) ≤ (x^p)⁻¹ := by
  have h : 0 < log x := by linarith
  have hs : (log x)^2 ≤ x := by
    have hh := Real.pow_div_factorial_le_exp (log x) h.le 3
    rw [Real.exp_log hx] at hh
    norm_num [Nat.factorial] at hh
    linarith only [hh,mul_le_mul_of_nonneg_right ht (sq_nonneg (log x))]
  rw [Real.rpow_mul (by positivity),Real.rpow_two,← Real.inv_rpow hx.le]
  exact Real.rpow_le_rpow (sq_nonneg _) (by field_simp;exact hs) hp.le

/-- Prescribe any fixed positive power of log n as the gain. The same
space works for every sufficiently large dimension and both step laws. -/
theorem logarithmic_gain {q p : ℝ} (hq : 2 ≤ q) (hp : 0 < p) :
    let α := 1-2/q
    let B := if q = 2 then 2 else q/2+2
    ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, 0 < N ∧
      EndpointConclusion q (2^(1+α)*B^(2*p)) D (fun n => ((log n)^p)⁻¹) N := by
  intro α B
  obtain ⟨D,hD,N,hN,X,G,V,H,S,hc,hq',hf⟩ :=
    gaussian_transport hq (show 0 < 2*p by positivity)
  have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((eventually_ge_atTop N).and
    ((hl.eventually (eventually_gt_atTop 0)).and
      ((Real.tendsto_log_atTop.comp hl).eventually (eventually_ge_atTop 6))))
  refine ⟨D,hD,K,hN.trans_le (hK K le_rfl).1,X,G,V,H,S,hc,hq',?_⟩
  intro n hn
  obtain ⟨he,hx,ht⟩ := hK n hn
  have hx' : 0 < log n := hx
  have ht' : 6 ≤ log (log n) := ht
  have hp' : 0 < log (log n) := by linarith
  have hr := remove_iterated_log hx' ht' hp
  obtain ⟨⟨f,hfar,hnear⟩,hobs⟩ := hf n he
  refine ⟨⟨f,hfar,fun x u => (hnear x u).trans (mul_le_mul_of_nonneg_left hr
    (by positivity))⟩,?_⟩
  intro M hM h Γ hΓ hmetric
  exact (mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by positivity)
    (by positivity)).mpr hr) (by positivity)).trans (hobs M h Γ hΓ hmetric)

open Endpoint Finset

/-- A weighted mean of the costs cannot exceed the largest cost. Apply the
finite sampling lemma to that single step. No rationality assumption or
approximation of the weights is required. -/
private theorem weighted_necessary {n M : ℕ} [NeZero M] {X : Type}
    [NormedAddCommGroup X] {g : Torus n M → X} {q Γ s : ℝ}
    (hq : 2 ≤ q) (hg : 0 ≤ Γ) (hs : 0 ≤ s) (h : Lengths g s)
    (p : (Fin n → Option Bool) → ℝ) (hp : ∀ u, 0 ≤ p u) (ht : ∑ u, p u = 1)
    (hb : long q g ^ (1/q) ≤ Γ * M * (∑ u, p u * cost q g (ternary M u)) ^ (1/q)) :
    (n:ℝ) ^ (1/q) ≤ Γ * M * s := by
  let a := fun u : Fin n → Option Bool => cost q g (ternary M u)
  obtain ⟨v,_,hv⟩ := exists_max_image univ a univ_nonempty
  have hu : ∑ u, p u * a u ≤ a v := by
    calc
      _ ≤ ∑ u, p u * a v := sum_le_sum fun u hmem =>
        mul_le_mul_of_nonneg_left (hv u hmem) (hp u)
      _ = _ := by rw [← sum_mul, ht, one_mul]
  have hq' : 0 < q := by linarith
  apply necessary hq hg hs h (fun _ : Unit => v)
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply Real.rpow_le_rpow (sum_nonneg fun u _ => mul_nonneg (hp u) (cost_nonneg _ _ _))
    _ (by positivity)
  simpa [a] using hu

/-- Quantitative corollary for every probability distribution on ternary
steps. The witness g is fixed before Γ and the real weights p are chosen.
Here none means zero, some false means −1 and some true means +1. -/
theorem arbitrary_ternary_law {q β : ℝ} (hq : 2 ≤ q) (hβ : 0 < β) :
    let α := 1-2/q
    let B := if q = 2 then 2 else q/2+2
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : CompleteSpace X) (_ : TopologicalSpace.SeparableSpace X),
      (∀ (k : ℕ) (v : Fin k → X),
        (∑ i, ‖v i‖ ^ q) ^ (1/q) ≤
          2^(1+α)*B^β * 𝔼 σ : Fin k → Bool, ‖∑ i, if σ i then v i else -v i‖) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
        ∀ (M : ℕ) [NeZero M], 2 ∣ M →
        ∃ g : (Fin n → ZMod M) → X,
          ∀ Γ : ℝ, 0 ≤ Γ → ∀ p : (Fin n → Option Bool) → ℝ,
            (∀ u, 0 ≤ p u) → (∑ u, p u = 1) →
            (∑ j : Fin n, 𝔼 x, ‖g (x + Pi.single j ((M/2:ℕ) : ZMod M)) - g x‖ ^ q) ^ (1/q) ≤
              Γ * M * (∑ u, p u * (𝔼 x, ‖g (x + ternary M u) - g x‖ ^ q)) ^ (1/q) →
            c * (log n / log (log n))^β ≤ Γ * (1 + (M:ℝ) / √(n:ℝ)) := by
  intro α B
  obtain ⟨D,hD,N,hN,X,G,V,H,S,hc,_,hf⟩ := gaussian_transport hq hβ
  refine ⟨X,G,V,H,S,hc,(8*D)⁻¹,by positivity,?_⟩
  have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop N,hl.eventually (eventually_gt_atTop 1)] with n hn hx
  change 1 < log (n:ℝ) at hx
  have hx' : 0 < log (n:ℝ) := by linarith
  have ht := Real.log_pos hx
  have hn' := hN.trans_le hn
  let _ : NeZero (side n) := ⟨(side_pos hn').ne'⟩
  let ε := (log (log n) / log n)^β
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨f,hfar,hnear⟩ := (hf n hn).1
  have hw : Lengths (m := side n) f (edge q D ε n) := ⟨hfar,hnear⟩
  intro M hM hd
  have hh := transfer hw hd (by unfold side; omega)
  refine ⟨f ∘ grid (M := M) (side n),?_⟩
  intro Γ hg p hp hsum hb
  have hs : 0 ≤ (↑(side n/M+1 : ℕ):ℝ) * edge q D ε n := by unfold edge; positivity
  have bound := factor_bound hn' hq hD he hg (NeZero.pos M)
    (weighted_necessary hq hg hs hh p hp hsum hb)
  rwa [show ε⁻¹ = (log n / log (log n))^β by
    unfold ε; rw [← Real.inv_rpow (by positivity), inv_div]] at bound

/-- One space works for every proposed metric constant Γ and side
multiplier A. For every sufficiently large n and each admissible M, one
map defeats *all* uniform finite samplings of ternary steps simultaneously.
This includes both the sign law and the full ternary law. -/
theorem no_fixed_multiple {q β : ℝ} (hq : 2 ≤ q) (hβ : 0 < β) :
    let α := 1-2/q
    let B := if q = 2 then 2 else q/2+2
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : CompleteSpace X) (_ : TopologicalSpace.SeparableSpace X),
      (∀ (k : ℕ) (v : Fin k → X),
        (∑ i, ‖v i‖ ^ q) ^ (1/q) ≤
          2^(1+α)*B^β * 𝔼 σ : Fin k → Bool, ‖∑ i, if σ i then v i else -v i‖) ∧
      ∀ Γ A : ℝ, 0 ≤ Γ → 0 < A → ∀ᶠ n : ℕ in atTop,
      ∀ (M : ℕ) [NeZero M], 2 ∣ M → (M:ℝ) ≤ A*√(n:ℝ) →
        ∃ f : (Fin n → ZMod M) → X,
          ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (law : Ω → Fin n → Option Bool),
            Γ * M * (𝔼 u, 𝔼 x, ‖f (x + ternary M (law u)) - f x‖ ^ q) ^ (1/q) <
            (∑ j : Fin n, 𝔼 x, ‖f (x + Pi.single j ((M/2:ℕ) : ZMod M)) - f x‖ ^ q) ^ (1/q) := by
  intro α B
  let p := β/2
  have hp : 0 < p := by unfold p;positivity
  obtain ⟨D,hD,N,hN,X,G,V,H,S,hc,_,hf⟩ := logarithmic_gain hq hp
  rw [show 2*p = β by unfold p;ring] at hc
  refine ⟨X,G,V,H,S,hc,?_⟩
  intro Γ A hg _
  have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := (tendsto_rpow_atTop hp).comp hl
  filter_upwards [eventually_ge_atTop N,hl.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_gt_atTop (8*D*(Γ*(1+A))))] with n hn hx ht
  change 0 < log (n:ℝ) at hx
  change 8*D*(Γ*(1+A)) < (log (n:ℝ))^p at ht
  have hn' := hN.trans_le hn
  have hs : 0 < √(n:ℝ) := Real.sqrt_pos_of_pos (by exact_mod_cast hn')
  let _ : NeZero (side n) := ⟨(side_pos hn').ne'⟩
  let ε := ((log n)^p)⁻¹
  have he : 0 < ε := by unfold ε;positivity
  obtain ⟨g,hfar,hnear⟩ := (hf n hn).1
  have hw : Lengths (m := side n) g (edge q D ε n) := ⟨hfar,hnear⟩
  intro M hM hd ha
  have hh := transfer hw hd (by unfold side;omega)
  refine ⟨g ∘ grid (M := M) (side n),fun Ω _ _ law => ?_⟩
  refine lt_of_not_ge fun h => ?_
  have hd' : 0 ≤ (↑(side n/M+1 : ℕ):ℝ) * edge q D ε n := by unfold edge;positivity
  have hc' := factor_bound hn' hq hD he hg (NeZero.pos M)
    (necessary hq hg hd' hh law h)
  have hh' := hc'.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl ((div_le_iff₀ hs).mpr ha)) hg)
  rw [inv_mul_le_iff₀ (by positivity),show ε⁻¹ = (log n)^p by unfold ε;rw [inv_inv]] at hh'
  exact ht.not_ge hh'

end SharpMetricCotype
