import SharpMetricCotype.Endpoint.Obstruction

open scoped BigOperators
namespace SharpMetricCotype
/-! ## Localisation and the square-root scale

The two possible rates in the endpoint question. The logarithms are
only used for sufficiently large natural numbers. -/

noncomputable def rateTwo (β : ℝ) (n : ℕ) :=
  (Real.log (Real.log n) / Real.log n) ^ β

noncomputable def rateAboveTwo (β : ℝ) (n : ℕ) :=
  Real.exp (-β * Real.log (Real.log n) / Real.log (Real.log (Real.log n)))

/-- The first and q-th moment bounds use the same constant. One space must
work simultaneously for every n ≥ N. The last assertion applies if either
of the two indicated metric inequalities holds for every map. -/
def EndpointConclusion (q C D : ℝ) (ε : ℕ → ℝ) (N : ℕ) : Prop :=
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
    (_ : CompleteSpace X) (_ : TopologicalSpace.SeparableSpace X),
    (∀ (k : ℕ) (v : Fin k → X),
      (∑ i, ‖v i‖ ^ q) ^ (1/q) ≤
        C * 𝔼 σ : Fin k → Bool, ‖∑ i, if σ i then v i else -v i‖) ∧
    (∀ (k : ℕ) (v : Fin k → X),
      (∑ i, ‖v i‖ ^ q) ^ (1/q) ≤
        C * (𝔼 σ : Fin k → Bool, ‖∑ i, if σ i then v i else -v i‖ ^ q) ^ (1/q)) ∧
    ∀ n : ℕ, N ≤ n →
      (let m := 4 * ⌈Real.sqrt n⌉₊
       ∃ f : (Fin n → ZMod m) → X,
         (∀ x j, 1 ≤ ‖f (x + Pi.single j ((m / 2 : ℕ) : ZMod m)) - f x‖) ∧
         ∀ x (u : Fin n → Option Bool),
           ‖f (x + (fun j => Endpoint.inc m (u j))) - f x‖ ≤
             D * (m : ℝ) ^ (-(1 - 2/q)) * ε n) ∧
      ∀ (M : ℕ) [NeZero M], 2 ∣ M → ∀ Γ : ℝ, 0 ≤ Γ →
        (let lhs (f : (Fin n → ZMod M) → X) :=
           (∑ j : Fin n, 𝔼 x, ‖f (x + Pi.single j ((M / 2 : ℕ) : ZMod M)) - f x‖ ^ q) ^ (1/q)
         (∀ f, lhs f ≤ Γ * M * (𝔼 σ : Fin n → Bool, 𝔼 x,
           ‖f (x + (fun j => if σ j then 1 else -1)) - f x‖ ^ q) ^ (1/q)) ∨
         (∀ f, lhs f ≤ Γ * M * (𝔼 u : Fin n → Option Bool, 𝔼 x,
           ‖f (x + (fun j => Endpoint.inc M (u j))) - f x‖ ^ q) ^ (1/q))) →
        (8*D)⁻¹ * (ε n)⁻¹ ≤ Γ * (1 + (M : ℝ) / Real.sqrt n)

/-- Shared reduction. This theorem requires finite witnesses as a hypothesis. -/
theorem endpoint_of_finite {q C D : ℝ} {ε : ℕ → ℝ} {N : ℕ}
    (hq : 2 ≤ q) (hc : 0 ≤ C) (hd : 0 < D) (hn : 0 < N)
    (he : ∀ n, N ≤ n → 0 < ε n)
    (pieces : ∀ n, N ≤ n → Nonempty (Endpoint.Piece n (Endpoint.side n) q C
      (Endpoint.edge q D (ε n) n))) :
    EndpointConclusion q C D ε N := by
  obtain ⟨X,G,V,H,S,h1,hq',hf⟩ := Endpoint.assemble hq hc N Endpoint.side
    (fun n => Endpoint.edge q D (ε n) n) (fun n h => Endpoint.side_pos (hn.trans_le h)) pieces
  refine ⟨X,G,V,H,S,h1,?_,?_⟩
  · intro k v
    simpa [Enflo.familyLp, Enflo.cubeLp, Enflo.rademacherSum, Enflo.Cube,
      Finset.expect_eq_sum_div_card, Fintype.card_fun] using hq' k v
  intro n h
  obtain ⟨f,hl⟩ := hf n h
  refine ⟨⟨f,hl.far,hl.near⟩,?_⟩
  intro M _ hM Γ hΓ hb
  exact Endpoint.obstruction (hn.trans_le h) hq hd (he n h) hΓ hM f hl hb


end SharpMetricCotype
