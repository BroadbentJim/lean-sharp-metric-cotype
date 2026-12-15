import SharpMetricCotype.Book.Averaging
import SharpMetricCotype.Endpoint.Reader
noncomputable section
open Finset Enflo Real
open scoped BigOperators
namespace SharpMetricCotype.Book
open Endpoint Lower Transport MeasureTheory

open Endpoint.Square Endpoint.Lattice Endpoint.Observation
namespace TentProduct
variable {I S E : Type} [Fintype I] [DecidableEq I] [Fintype S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} (hk : 0 < k) (p : S → I → ℤ)

abbrev Noise (I : Type) (k : ℕ) := I → ↥(Tent.sites k 0)
def shiftSample (x : S) (u : Noise I k) : Sample k p :=
  fun i => ⟨p x i + (u i).val,contains k p (x,i) (by
    have h := (u i).property
    simp only [Tent.sites,mem_Icc] at h ⊢
    omega)⟩

def mass (u : Noise I k) := (∏ i, Tent.amp k (u i).val / Real.sqrt (Tent.energy k))^2

include hk in
lemma change_sample {X : Type} [AddCommMonoid X] (x : S) (f : ℝ → Sample k p → X)
    (h : ∀ w, f 0 w = 0) :
    ∑ w, f ((kernel hk p).root x w ^ 2) w =
      ∑ u : Noise I k, f (mass u) (shiftSample p x u) := by
  symm
  have hi : Function.Injective (shiftSample (k := k) p x) := by
    intro u v he
    funext i; apply Subtype.ext
    exact add_left_cancel (a := p x i) (congrArg Subtype.val (congrFun he i))
  apply Fintype.sum_of_injective _ hi
  · intro w hw
    have hz : (kernel hk p).root x w = 0 := by
      by_contra hn
      have hh (i : I) : (w i).val - p x i ∈ Tent.sites k 0 := by
        have h' : (w i).val ∈ Tent.sites k (p x i) := by
          by_contra he
          apply hn
          change ∏ j, (coord hk p).root (x,j) (w j) = 0
          exact prod_eq_zero (mem_univ i) (by simp [coord,Tent.law,Tent.outside he])
        simp only [Tent.sites,mem_Icc] at h' ⊢
        omega
      apply hw
      refine ⟨fun i => ⟨_,hh i⟩,?_⟩
      funext i;apply Subtype.ext;simp [shiftSample]
    rw [hz,zero_pow (by decide : 2 ≠ 0),h]
  intro u
  have he : (kernel hk p).root x (shiftSample p x u) =
      ∏ i, Tent.amp k (u i).val / Real.sqrt (Tent.energy k) := by
    change ∏ j, (coord hk p).root (x,j) (shiftSample p x u j) = _
    simp [shiftSample,coord,Tent.law]
  rw [he];rfl


include hk in
lemma coupled (x y : S) (e : Sample k p → S) (g : S → ℝ) (c : ℝ)
    (h : ∀ u : Noise I k, |g (e (shiftSample p x u)) - g (e (shiftSample p y u))| ≤ c) :
    |(kernel hk p).smooth e g x - (kernel hk p).smooth e g y| ≤ c := by
  have he (a : S) : (kernel hk p).smooth e g a =
      ∑ u : Noise I k, mass u * g (e (shiftSample p a u)) :=
    change_sample hk p a (fun r w => r * g (e w)) (fun w => zero_mul _)
  have hm : ∑ u : Noise I k, mass u = 1 :=
    (change_sample hk p x (fun r _ => r) (fun _ => rfl)).symm.trans ((kernel hk p).unit x)
  rw [he,he,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ u : Noise I k, mass u * c := by
      refine sum_le_sum fun u _ => ?_
      have hh : 0 ≤ mass u := sq_nonneg _
      rw [← mul_sub,abs_mul,abs_of_nonneg hh]
      exact mul_le_mul_of_nonneg_left (h u) hh
    _ = _ := by rw [← sum_mul,hm,one_mul]

end TentProduct
open TentProduct Model
variable {n b l s : ℕ} {τ M : ℝ}

lemma back_lip (x y : Idx n → ℤ) :
    (box n b).d ((box n b).back x) ((box n b).back y) ≤ dist x y := by
  rw [Box.d,dist_pi_le_iff dist_nonneg]
  intro i
  refine le_trans ?_ (dist_le_pi_dist x y i)
  rw [Int.dist_eq',Int.dist_eq']
  exact_mod_cast (show |(clip b (x i)).val - (clip b (y i)).val| ≤ |x i - y i| by
    have h := abs_le.mp (le_refl |x i - y i|)
    simp only [clip,abs_le];omega)

def special (c z : Grid n b) (s : ℕ) (τ : ℝ) :=
  (univ.filter fun i => τ < dist ((box n b).z z i) ((box n b).z c i)).card ≤ s


def smear (c : Grid n b) (hl : 0 < l) (hb : 0 < (b:ℝ))
    (hs : 80*(s:ℝ) ≤ (M/b/2)^2 * (l:ℝ)^2) (hM : 0 ≤ M) (ht : 0 ≤ τ) :
    Kernel (fun z w => (box n b).d z w / b) M ((τ+2*l)/b) (fun z => special c z s τ) where
  f := ((box n b).channel hl c s).smooth ((box n b).output l s c)
  bound h := Observation.bound _ _ h
  price := by
    intro g hg x y
    refine (smooth_lip _ _ hg x y).trans ?_
    rw [mul_one,← mul_div_assoc,← div_mul_eq_mul_div]
    exact (box n b).price hl c hs (by positivity) x y
  couple := by
    intro g B hB hg x y
    let X := (box n b).z
    let p := fun z => soft (X c) s (X z)
    refine coupled hl p x y ((box n b).output l s c) g _ ?_
    intro u
    let ξ := fun i => (u i).val
    refine (hg _ _).trans ((mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (back_lip (b := b) (p x + ξ) (p y + ξ)) hb.le) hB).trans ?_)
    rw [dist_add_right]
    have h : dist (p x) (p y) ≤ 2*dist (X x) (X y) := by
      rw [dist_pi_le_iff (by positivity : 0 ≤ 2*dist (X x) (X y))]
      intro i;rw [Int.dist_eq];exact soft_lip _ _ _ _ _
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h hb.le) hB).trans_eq
      (by unfold Box.d X;ring)
  near := by
    intro g B hB hg x hx
    refine Observation.near _ _ x ?_
    intro w hw
    refine (hg _ _).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right ?_ hb.le) hB)
    let X := (box n b).z
    have hc := cut_le (X c) s (X x) ht hx
    refine ((box n b).contract _ _).trans ?_
    rw [dist_pi_le_iff (by positivity : 0 ≤ τ+2*l)]
    intro i
    refine (dist_triangle _ (soft (X c) s (X x) i) _).trans (add_le_add ?_ ?_)
    · rw [dist_comm];exact (Lattice.move _ _ _ i).trans hc
    rw [dist_comm];exact kernel_support hl (fun z => soft (X c) s (X z)) x w hw i



end SharpMetricCotype.Book
