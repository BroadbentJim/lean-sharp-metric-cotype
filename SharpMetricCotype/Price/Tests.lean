import SharpMetricCotype.Price.Fields

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Book Endpoint Lower MeasureTheory Noise
namespace Projected
variable {X Ω Z W J I : Type} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    [Fintype I] {A u L τ : ℝ} {j k : ℕ}
    {B : Model X Ω Z W J} {e : Z → I → ℝ} {R : Channel A}
    {P : Field X Ω (I → R.Z)}
variable (B e R)
def tests (j : ℕ) (u : ℝ) : Tests X where
  ok f := f = 0 ∨ 1 ≤ u ∧ ((B.U ≤ u ∧ ∀ x, |f x| ≤ 1) ∨
    ∃ P, Good B e R j u P ∧ f = out B e R P)
  zero := Or.inl rfl
  neg := by
    rintro f (rfl|⟨hu,(⟨h,hf⟩|⟨P,hP,rfl⟩)⟩)
    · simp
    · exact Or.inr ⟨hu,Or.inl ⟨h,by simpa using hf⟩⟩
    exact Or.inr ⟨hu,Or.inr ⟨-P,hP.neg,(map_neg _ _).symm⟩⟩
  bound := by
    rintro f (rfl|⟨hu,(⟨h,hf⟩|⟨P,hP,rfl⟩)⟩)
    · simp
    · exact hf
    exact hP.output e

def raw (j : ℕ) : Profile X where
  test := tests B e R j
  off := by intro u f hu h;exact h.resolve_right (fun h => hu.not_ge h.1)
  mono := by
    rintro u v f huv (h|⟨hu,(⟨h,hf⟩|⟨P,hP,rfl⟩)⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hu.trans huv,Or.inl ⟨h.trans huv,hf⟩⟩
    exact Or.inr ⟨hu.trans huv,Or.inr ⟨P,hP.mono (zero_le_one.trans hu) huv,rfl⟩⟩


lemma realize {f} (hu : 0 ≤ u) (hs : u < B.U) (h : ((raw B e R j).test u).ok f) :
    ∃ P, Good B e R j u P ∧ f = out B e R P ∧ (u < 1 → P = 0) := by
  rcases h with rfl|⟨ht,(⟨hh,_⟩|⟨P,h,hf⟩)⟩
  · exact ⟨0,zero B e R j hu,(map_zero _).symm,fun _ => rfl⟩
  · exact (hs.not_ge hh).elim
  exact ⟨P,h,hf,fun h => (h.not_ge ht).elim⟩


end Projected

end SharpMetricCotype.Price
