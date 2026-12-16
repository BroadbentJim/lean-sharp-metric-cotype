import SharpMetricCotype.Price.Marginal

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

open Endpoint
namespace Bits
variable {I : Type} [Fintype I] [DecidableEq I]

lemma square_diff {J : Type} [Fintype J] (u v : J → ℝ)
    (hu : size u = 1) (hv : size v = 1) :
    ∑ j, |u j ^ 2 - v j ^ 2| ≤ 2 * size (u-v) := by
  have he (j : J) : |u j ^ 2 - v j ^ 2| = |(u-v) j| * |u j + v j| := by
    rw [← abs_mul,Pi.sub_apply]; congr 1; ring
  simp_rw [he]
  have hs := schwarz (fun i => |(u-v) i|) (fun i => |u i + v i|)
  have h : size (fun i => u i + v i) ≤ 2 := (eu_add _ _).trans (by rw [hu,hv];norm_num)
  have h' := mul_le_mul_of_nonneg_left h (size_nn (u-v))
  rw [mul_comm (2:ℝ)]
  refine le_trans ?_ h'
  simpa only [size,sq_abs] using hs

lemma bit_upper (x y : UnitBit) :
    size (bitObs.root x - bitObs.root y)^2 ≤ 4*(x.val-y.val)^2 := by
  rw [size_sq]
  change ∑ i : Bool, (bit x.val i - bit y.val i)^2 ≤ _
  rw [bit_distance]
  exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le
    (by nlinarith) (by nlinarith))

def distSq (s : Finset I) (x y : I → UnitBit) := ∑ i ∈ s, ((x i).val - (y i).val)^2

lemma read_dist (s : Finset I) (x y : I → UnitBit) :
    tv (read s x - read s y) ≤ 4 * Real.sqrt (distSq s x y) := by
  let X := mask s x (fun _ => origin)
  let Y := mask s y (fun _ => origin)
  let B := bitObs.tensor I
  have hd : size (B.root X - B.root Y) ≤ 2* Real.sqrt (distSq s x y) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (show 0 ≤ distSq s x y from sum_nonneg fun _ _ => sq_nonneg _)]
    refine (bitObs.tensor_dist X Y).trans ?_
    unfold distSq
    rw [← sum_subset (subset_univ s) (fun i _ hi => show
      size (bitObs.root (X i) - bitObs.root (Y i))^2 = 0 by simp [X,Y,mask,hi,size]),mul_sum]
    apply sum_le_sum
    intro i hi
    norm_num [X,Y,mask,hi]
    exact bit_upper _ _
  exact (square_diff (B.root X) (B.root Y) (B.one _) (B.one _)).trans
    (by linarith)

variable {r : ℝ}

def scale (hr : 1 ≤ r) (x : UnitBit) : UnitBit :=
  ⟨x.val/(2*r),div_nonneg x.property.1 (by positivity),
    (div_le_one (by positivity : 0 < 2*r)).mpr (by linarith [x.property.2])⟩

lemma affinity_lower (hr : 1 ≤ r) (x y : UnitBit) :
    (x.val-y.val)^2 ≤ 4*r^2*(1-bitObs.affinity (scale hr x) (scale hr y)) := by
  have h (z : UnitBit) : 1 + (scale hr z).val^2 ≤ 5/4 := by
    have h1 : (scale hr z).val ≤ 1/2 := by
      unfold scale; dsimp
      rw [div_le_iff₀ (by positivity)]
      linarith [z.property.2]
    nlinarith [(scale hr z).property.1]
  have he := bitObs.hellinger (scale hr x) (scale hr y)
  rw [size_sq] at he
  change ∑ i : Bool, (bit (scale hr x).val i - bit (scale hr y).val i)^2 = _ at he
  rw [bit_distance] at he
  have ha := (bitObs.affinity_interval (scale hr x) (scale hr y)).2
  have hh := (div_eq_iff (by positivity)).mp he
  have hd := mul_le_mul_of_nonneg_left
    (mul_le_mul (h x) (h y) (by positivity) (by norm_num))
    (by linarith : 0 ≤ 2 * (1-bitObs.affinity (scale hr x) (scale hr y)))
  rw [← hh] at hd
  have hx : (scale hr x).val - (scale hr y).val = (x.val-y.val)/(2*r) :=
    (sub_div _ _ _).symm
  rw [hx,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)] at hd
  nlinarith only [hd,mul_nonneg (sq_nonneg r) (sub_nonneg.mpr ha)]

def observation (hr : 1 ≤ r) (x : I → UnitBit) :=
  (bitObs.tensor I).root (scale hr ∘ x)

theorem overlap (hr : 1 ≤ r) (x y : I → UnitBit) :
    distSq univ x y * (∑ z, observation hr x z * observation hr y z) ≤ 4*r^2 := by
  change distSq univ x y * (bitObs.tensor I).affinity (scale hr ∘ x) (scale hr ∘ y) ≤ _
  rw [Observation.affinity_tensor]
  exact product_overlap _ _ _ (by positivity) (fun _ => bitObs.affinity_interval _ _)
    (fun i => affinity_lower hr (x i) (y i))


theorem observation_dist (hr : 1 ≤ r) (x y : I → UnitBit) :
    size (observation hr x - observation hr y) ≤ Real.sqrt (distSq univ x y) / r := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,Real.sq_sqrt (show 0 ≤ distSq univ x y from sum_nonneg fun _ _ => sq_nonneg _)]
  refine (bitObs.tensor_dist (scale hr ∘ x) (scale hr ∘ y)).trans ?_
  unfold distSq
  rw [sum_div]
  refine sum_le_sum fun i _ => (bit_upper _ _).trans_eq ?_
  simp only [Function.comp_apply,scale,← sub_div]
  field_simp; ring

end Bits

end SharpMetricCotype.Price
