import SharpMetricCotype.Endpoint.AboveTwo

/-! Integrating the two simultaneous edge estimates and the long witness. -/
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

open Lower MeasureTheory
variable {S I : Type} [Fintype S] [Fintype I] {α U V : ℝ}

def capped (U V u : ℝ) := min U (u*V)

lemma cap_eq (hU : 0 < U) {u : ℝ} :
    capped U V u = U * min 1 (u * (V/U)) := by
  rw [capped,mul_min_of_nonneg _ _ hU.le,mul_one, show U * (u*(V/U)) = u * V by field_simp]

lemma cap_int (ha : 0 < α) (ha' : α < 1) (hU : 0 < U) (hV : 0 < V) :
    IntegrableOn (fun u => density α u * capped U V u) (Set.Ioi 0) := by
  let d : Bool → Bool → ℝ := fun _ _ => 1
  have hd (x y) : 0 ≤ d x y := zero_le_one
  have h : Detected d true false 1 := by
    exact ⟨le_rfl, fun i => if i then 1 else 0,
      by intro i; cases i <;> norm_num,
      by intro i j; cases i <;> cases j <;> norm_num [d],rfl,rfl⟩
  have hm : ∑ i, (delta true - delta false) i = 0 := by simp [delta]
  have hh := (P_integrable hd ha ha' true hm
    (show 0 ≤ V/U by positivity)).const_mul U
  apply IntegrableOn.congr_fun hh _ measurableSet_Ioi
  intro u hu
  change 0 < u at hu
  dsimp only
  rw [P_delta hd zero_lt_one h (by positivity : 0 ≤ u*(V/U)),mul_one,cap_eq hU,mul_left_comm]

lemma cap_mass (α : ℝ) (hU : 0 < U) (hV : 0 < V) :
    mass α (capped U V) = U^(1-α) * V^α * scale α := by
  have hh := mass_scale α (div_pos hV hU) (fun u => min 1 u)
  rw [show capped U V = fun u => U * min 1 (u*(V/U)) from funext fun _ => cap_eq hU]
  calc
    _ = U * mass α (fun u => min 1 (u*(V/U))) := by
      simp only [mass,mul_left_comm _ U,integral_const_mul]
    _ = _ := by
      rw [hh,Real.div_rpow hV.le hU.le,Real.rpow_sub hU,Real.rpow_one]
      unfold scale
      ring

lemma Profile.far {P : Profile S} (ha : 0 < α) {x y : S}
    (h : ∃ f, (P.test 1).ok f ∧ 1/4 ≤ f y - f x) :
    1/α * (1/4) ≤ P.level α (delta x - delta y) := by
  obtain ⟨f,hf,hxy⟩ := h
  have hi := integral_mono_ae ((tail_int ha zero_lt_one).mul_const (1/4))
    (P.integrable ha (delta x - delta y))
  rw [integral_mul_const] at hi
  have he : mass α (tail 1) = 1/α := by rw [tail_mass ha zero_lt_one,Real.one_rpow]
  rw [← he]
  apply hi
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with u hu
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (density_nn _ hu)
  rw [tail]
  split
  · rename_i h
    rw [one_mul]
    apply le_trans _ ((P.test u).delta_ge ((P.test u).neg (P.mono h hf)))
    simp only [Pi.neg_apply]; linarith
  rw [zero_mul]
  exact (P.test _).nonneg _

def capCost (α B : ℝ) (U V : I → ℝ) :=
  1/α * B + ∑ i, (U i)^(1-α) * (V i)^α * scale α

lemma Profile.near {P : Profile S} (ha : 0 < α) (ha' : α < 1)
    {B : ℝ} {U V : I → ℝ} (hU : ∀ i, 0 < U i) (hV : ∀ i, 0 < V i)
    {x y : S} (h : ∀ u, 1 ≤ u → ∀ f, (P.test u).ok f →
      f x - f y ≤ B + ∑ i, capped (U i) (V i) u) :
    P.level α (delta x - delta y) ≤ capCost α B U V := by
  have ht := (tail_int ha zero_lt_one).mul_const B
  have hs (i : I) (_ : i ∈ univ) := cap_int ha ha' (hU i) (hV i)
  have hsum : IntegrableOn (fun u => ∑ i, density α u * capped (U i) (V i) u)
      (Set.Ioi 0) := integrable_finsetSum univ hs
  have hi := integral_mono_ae (P.integrable ha (delta x - delta y)) (ht.add hsum)
  simp only [Pi.add_apply] at hi
  rw [integral_add ht hsum, integral_finsetSum _ hs, integral_mul_const] at hi
  have he : mass α (tail 1) = 1/α := by rw [tail_mass ha zero_lt_one,Real.one_rpow]
  unfold capCost
  rw [← he]
  simp_rw [← fun i => cap_mass α (hU i) (hV i)]
  apply hi
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with u hu
  change 0 < u at hu
  simp only [Pi.add_apply,← mul_sum,mul_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (density_nn _ hu)
  rw [tail]
  split
  · rename_i h1
    rw [one_mul]
    exact (P.test u).delta_le (h u h1)
  · rename_i h1
    rw [P.off_value _ (lt_of_not_ge h1),zero_mul,zero_add]
    exact sum_nonneg fun i _ => le_min (hU i).le (mul_nonneg hu.le (hV i).le)

end SharpMetricCotype.Endpoint
