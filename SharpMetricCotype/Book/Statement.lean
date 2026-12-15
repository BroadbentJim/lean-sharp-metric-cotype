import SharpMetricCotype.Combination.Common
import SharpMetricCotype.Book.Above
import SharpMetricCotype.Book.Two

open scoped BigOperators

namespace SharpMetricCotype
/-- Localisation at two. A single separable Banach space and the two lengths
at every sufficiently large dimension, with the first-moment constant
2 times 2 raised to β. See `EndpointConclusion` for the
full quantifiers, including both step laws and every positive even side. -/
theorem gaussian_two {β : ℝ} (hβ : 0 < β) :
    ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, 0 < N ∧
      EndpointConclusion 2 (2 * (2:ℝ)^β) D (rateTwo β) N := by
  have hd := div_pos (Endpoint.Square.price_pos hβ)
    (sub_pos.mpr (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hβ)))
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
    (((Filter.eventually_gt_atTop (0:ℕ)).and
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (Filter.eventually_gt_atTop 0))).and
      ((Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
        (Filter.eventually_ge_atTop 1)))
  have hn := (hN N le_rfl).1.1
  refine ⟨_,hd,N,hn,endpoint_of_finite le_rfl (by positivity) hd hn ?_ ?_⟩
  · intro n h
    have hx : 0 < Real.log n := (hN n h).1.2
    have hl : 1 ≤ Real.log (Real.log n) := (hN n h).2
    unfold rateTwo;positivity
  intro n h
  exact Book.two hβ (hN n h).1.1 (hN n h).1.2 (hN n h).2


/-- The improved rate above two. The proof uses Laplace-smoothed ranks,
power weights and transport of one shared Gaussian observation. -/
theorem gaussian_above_two {q β : ℝ} (hq : 2 < q) (hβ : 0 < β) :
    ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, 0 < N ∧
      EndpointConclusion q (2^(1+(1-2/q)) * (q/2+2)^β) D (rateTwo β) N :=
  (Book.Parameters.ofExponents hq hβ).global_result hq rfl

/-- The joint theorem, including both laws on every positive even side.
The rate function is (log log n / log n)^β at every exponent. -/
theorem gaussian_transport {q β : ℝ} (hq : 2 ≤ q) (hβ : 0 < β) :
    let α := 1-2/q
    let B := if q = 2 then 2 else q/2+2
    ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, 0 < N ∧
      EndpointConclusion q (2^(1+α) * B^β) D
        (fun n => (Real.log (Real.log n) / Real.log n)^β) N := by
  rcases hq.eq_or_lt with rfl|h
  · simpa using! gaussian_two hβ
  simp only [ite_eq_right h.ne']
  exact gaussian_above_two h hβ

/-- The first-page theorem of *Failure of the square-root scale in metric cotype*.
Here true and false encode the two signs. The constant D is independent
of n, x and the step. -/
theorem keep_the_noise (q β : ℝ) (hq : 2 ≤ q) (hβ : 0 < β) :
    let α := 1 - 2/q
    let B := if q = 2 then 2 else q/2+2
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : CompleteSpace X) (_ : TopologicalSpace.SeparableSpace X),
    (∀ k : ℕ, ∀ v : Fin k → X,
      (∑ i, ‖v i‖ ^ q) ^ (1/q) ≤ (2^(1+α)*B^β) *
        ((∑ σ : Fin k → Bool, ‖∑ i, if σ i then v i else -v i‖) / (2:ℝ)^k)) ∧
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in Filter.atTop,
      let m := 4 * ⌈Real.sqrt n⌉₊
      ∃ f : (Fin n → ZMod m) → X,
        (∀ x i, 1 ≤ ‖f (x + Pi.single i ((m/2 : ℕ) : ZMod m)) - f x‖) ∧
        ∀ x (ξ : Fin n → ZMod m), (∀ i, ξ i = -1 ∨ ξ i = 0 ∨ ξ i = 1) →
          ‖f (x + ξ) - f x‖ ≤
            D * (m:ℝ)^(-α) * (Real.log (Real.log n)/Real.log n)^β := by
  obtain ⟨D,hD,N,_,X,G,V,H,S,hc,_,hf⟩ := gaussian_transport hq hβ
  refine ⟨X,G,V,H,S,?_,D,hD,Filter.eventually_atTop.mpr ⟨N,?_⟩⟩
  · simpa [Finset.expect_eq_sum_div_card,Fintype.card_fun] using hc
  intro n hn m
  obtain ⟨f,hfar,hnear⟩ := (hf n hn).1
  refine ⟨f,hfar,?_⟩
  intro x ξ hξ
  have step (i : Fin n) : ∃ a, Endpoint.inc m a = ξ i := by
    rcases hξ i with h|h|h
    · exact ⟨some false,h.symm⟩
    · exact ⟨none,h.symm⟩
    exact ⟨some true,h.symm⟩
  choose a ha using step
  rw [← funext ha]
  exact hnear x a

end SharpMetricCotype
