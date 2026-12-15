import SharpMetricCotype.Book.Smooth
noncomputable section
open Finset Enflo Real
open scoped BigOperators
namespace SharpMetricCotype.Book
open Endpoint Lower Transport Gaussian MeasureTheory

open Endpoint.Square Endpoint.Lattice Endpoint.Observation
variable {n b K : ℕ} [NeZero (4*b)]
namespace Schedule
variable (S : Schedule n b K)


lemma axis_reading (x : Position n b) (j : Fin n) :
    ∃ g : Grid n b → ℝ, (∀ z, |g z| ≤ 1) ∧
      (∀ z w, |g z-g w| ≤ (box n b).d z w / b) ∧ g (code x) = 1 ∧
        g (code (x+axis (4*b) j)) = 0 := by
  have hb := NeZero.pos (4*b)
  have hp : 0 < (b:ℝ) := by exact_mod_cast (by omega : 0 < b)
  let y := x+axis (4*b) j
  obtain ⟨k,hk⟩ := opp (x j)
  let i : Idx n := (j,k)
  let v (z : Grid n b) : ℝ := (z i).val
  have hv (z : Grid n b) : v z ∈ Set.Icc (0:ℝ) b := by
    unfold v
    constructor
    · exact_mod_cast (mem_Icc.mp (z i).property).1
    · exact_mod_cast (mem_Icc.mp (z i).property).2
  have he : |v (code x) - v (code y)| = b := by
    unfold v y i Square.code
    simp only [Pi.add_apply,axis,Pi.single_eq_same]
    exact_mod_cast hk
  let g (z : Grid n b) := |v z - v (code y)| / b
  refine ⟨g,?_,?_,?_,?_⟩
  · intro z
    unfold g
    rw [abs_of_nonneg (by positivity : 0 ≤ |v z - v (code y)| / b)]
    rw [div_le_one hp,abs_le]
    constructor <;> linarith [(hv z).1,(hv z).2,(hv (code y)).1,(hv (code y)).2]
  · intro a d
    unfold g
    rw [← sub_div,abs_div,abs_of_pos hp]
    refine div_le_div_of_nonneg_right ?_ hp.le
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
    exact dist_le_pi_dist ((box n b).z a) ((box n b).z d) i
  · unfold g;rw [he,div_self hp.ne']
  · simp [g,y]



lemma witness (c x : Position n b) (v : Directions n) (I : Finset (Fin K)) :
    let f := fun y => |S.signal 1 c x (push x v I y) - S.signal 1 c (next x v) y|
    Integrable f S.avg.μ ∧ S.avg.av f ≤ S.model.toll S.η I := by
  classical
  intro f
  have hi : Integrable f S.avg.μ := by
    refine Ranks.bounded S.avg.μ (((S.measurable 1 c x).comp
      (shift_cont I (offset (next x v) x)).measurable).sub
        (S.measurable 1 c (next x v))).norm (a := 1) ?_
    intro y
    change |(|S.signal 1 c x (push x v I y) - S.signal 1 c (next x v) y|)| ≤ 1
    rw [abs_abs]
    have h1 := S.range 1 c x (push x v I y)
    have h2 := S.range 1 c (next x v) y
    exact abs_le.mpr ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩
  refine ⟨hi,?_⟩
  rw [S.avg.eq hi]
  have hc : (({c} : Finset _).card:ℝ) ≤ (n:ℝ)^2 := by
    simp only [card_singleton,Nat.cast_one]
    exact one_le_pow₀ S.npos
  have h := S.oscillation hc (singleton_nonempty _) x v I (u := 1) (by norm_num)
  have he (y : Air n K) :
      (⨆ z : (↑({c} : Finset _) : Type), |S.signal 1 z.val x (push x v I y) -
        S.signal 1 z.val (next x v) y|) = f y := by
    let _ : Nonempty (↑({c} : Finset _) : Type) := ⟨⟨c,mem_singleton_self _⟩⟩
    simp [f]
  simp_rw [he] at h
  have hn : 0 ≤ ∫ y, f y ∂S.μ := integral_nonneg (fun _ => abs_nonneg _)
  have hl : 12 ≤ S.L^2 := by nlinarith [S.setup.large]
  change (∫ y, f y ∂S.μ) ≤ _
  linarith only [h,mul_le_mul_of_nonneg_right hl hn]

lemma far (hK : 0 < K) (c : Position n b) (j : Fin n) :
    ∃ f, ((S.model.tower 0).test 1).ok f ∧ 1/4 ≤ f c - f (c+axis (4*b) j) := by
  classical
  obtain ⟨g,hg,hl,h1,h0⟩ := axis_reading c j
  let P : Field (Position n b) (Air n K) (Grid n b) := fun x y z => S.signal 1 c x y * g z
  let B := S.model
  have lip : B.Lip 1 P := by
    intro x y z w
    dsimp only [P]
    rw [← mul_sub,abs_mul,one_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (show |S.signal 1 c x y| ≤ 1 by rw [abs_of_nonneg (S.range _ _ _ _).1];exact (S.range _ _ _ _).2)).trans (hl _ _)
  have h : B.Good 0 1 P := by
    refine ⟨fun x z => (S.measurable 1 c x).mul_const (g z),?_,?_,fun _ => ⟨lip,lip.mono (S.mp _),{c},by simp,?_⟩,fun h => (hK.not_ge h).elim⟩
    · intro x y z
      dsimp only [P]
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hg z)).trans (show |S.signal 1 c x y| ≤ 1 by rw [abs_of_nonneg (S.range _ _ _ _).1];exact (S.range _ _ _ _).2)
    · intro x v I
      obtain ⟨hi,he⟩ := S.witness c x v I
      refine ⟨_,hi,?_,fun y z => ?_⟩
      · rw [one_mul,Model.tag,ite_eq_left (show 0 < B.K from hK)]
        exact he
      dsimp only [P]
      rw [← sub_mul,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hg z)
    intro x y hn z
    have hh : S.signal 1 c x y = 0 := by
      refine le_antisymm (le_of_not_gt fun hp => ?_) (S.range _ _ _ _).1
      exact hn ⟨c,mem_singleton_self _,Gaussian.support S.p _ _ hp⟩
    simp [P,hh]
  refine ⟨B.read P,?_,?_⟩
  · rw [Model.tower,min_eq_left (Nat.zero_le _)]
    exact Or.inr ⟨le_rfl,Or.inr ⟨P,h,rfl⟩⟩
  change 1/4 ≤ S.avg.av (fun y => S.signal 1 c c y*g (code c)) -
    S.avg.av (fun y => S.signal 1 c (c+axis (4*b) j) y*g (code (c+axis (4*b) j)))
  simp only [h1,h0,S.self,mul_one,mul_zero,S.avg.const]
  norm_num

lemma fits {α ρ : ℝ}
    (herr : 4*S.η * ((S.η⁻¹)^α) * liftCost ≤ (1-ρ)/4 * ρ^K)
    (hread : S.M K*(1/b) ≤ (1/(b:ℝ))^α*ρ^K)
    (htail : (1/(n:ℝ))^α ≤ (1/(b:ℝ))^α*ρ^K)
    (hsmall : S.η^α ≤ ρ^K)
    (hcount : (K:ℝ)*S.η ≤ ρ^K)
    (hpay : ∀ i, (1/S.r i)^(1-α) * (S.D i)^α ≤ S.η) :
    S.model.Fits S.cost α ρ := by
  exact ⟨herr,hread,htail,hsmall,by rw [Fintype.card_fin];exact hcount,hpay⟩

theorem construct {q ρ : ℝ} (hq : 2 < q) (hl : 0 < ρ) (hl' : ρ < 1)
    (hK : 0 < K)
    (hf : S.model.Fits S.cost (1-2/q) ρ) :
    let α := 1-2/q
    Nonempty (Piece n (4*b) q (cotypePrice α ρ)
      (Model.factorCost α ρ * ((1/(b:ℝ))^α*ρ^K))) := by
  exact Model.piece hq hl hl' S.smoothable S.translated
    (fun i => one_div_pos.mpr (S.rp i)) S.mono (fun _ _ => rfl) (S.far hK) hf

end Schedule

end SharpMetricCotype.Book
