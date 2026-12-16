import SharpMetricCotype.Endpoint.Assembly

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Endpoint
/-- Common side first. The universe agrees with Endpoint.First and Piece. -/
def Feasible (q C δ Γ : ℝ) : Prop :=
  0 ≤ Γ ∧ ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 0 < n →
    ∃ (m : ℕ) (_ : NeZero m), 4 ∣ m ∧ (m:ℝ) ≤ A * (n:ℝ)^(1/2+δ) ∧
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      First X q C → Admissible X q n m (Γ ^ q)

def price (q C δ : ℝ) := sInf {Γ | Feasible q C δ Γ}

end SharpMetricCotype.Price
