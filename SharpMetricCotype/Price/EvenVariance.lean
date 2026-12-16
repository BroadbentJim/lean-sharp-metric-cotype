import SharpMetricCotype.Lower

noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Price

namespace Parity
variable {n : ℕ}

def rev (x : Cube n) : Cube n := fun i => !(x i)
def flip (x : Cube n) (i : Fin n) := Function.update x i (!(x i))
def variance (f : Cube n → ℝ) := (𝔼 x, f x ^ 2) - (𝔼 x, f x)^2
def energy (f : Cube n → ℝ) := ∑ i, 𝔼 x, ((f x - f (flip x i))/2)^2

def join (b : Bool) (x : Cube n) : Cube (n+1) := Fin.cons b x

@[simp] lemma join_zero (b : Bool) (x : Cube n) : join b x 0 = b := by simp [join]
@[simp] lemma join_succ (b : Bool) (x : Cube n) (i : Fin n) :
    join b x i.succ = x i := by simp [join]

lemma flip_zero (b : Bool) (x : Cube n) : flip (join b x) 0 = join (!b) x := by
  funext i; cases i using Fin.cases <;> simp [flip]

lemma flip_succ (b : Bool) (x : Cube n) (i : Fin n) :
    flip (join b x) i.succ = join b (flip x i) := by
  funext j
  cases j using Fin.cases with
  | zero => simp [flip,Ne.symm (Fin.succ_ne_zero i)]
  | succ j => by_cases h : j = i <;> simp [flip,h]

lemma rev_join (b : Bool) (x : Cube n) : rev (join b x) = join (!b) (rev x) := by
  funext i; cases i using Fin.cases <;> simp [rev]

lemma halves (f : Cube (n+1) → ℝ) :
    (𝔼 x, f x) = 𝔼 y : Cube n, ((f (join true y) + f (join false y))/2) := by
  let e : Cube n × Bool ≃ Cube (n+1) :=
    ⟨fun z => join z.2 z.1,fun x => (fun i => x i.succ,x 0),
      by intro z; simp,by intro z; funext i; cases i using Fin.cases <;> simp⟩
  rw [← Fintype.expect_equiv e (fun z => f (join z.2 z.1)) f (fun _ => rfl),
    ← univ_product_univ,expect_product]
  apply expect_congr rfl
  intro y _
  rw [expect_eq_sum_div_card]
  simp

def plus (f : Cube (n+1) → ℝ) (x : Cube n) :=
  (f (join true x) + f (join false x))/2
def minus (f : Cube (n+1) → ℝ) (x : Cube n) :=
  (f (join true x) - f (join false x))/2

theorem variance_split (f : Cube (n+1) → ℝ) :
    variance f = variance (plus f) + 𝔼 x, minus f x ^ 2 := by
  unfold variance
  rw [halves f,halves,sub_add_eq_add_sub,← expect_add_distrib]
  congr 1
  apply expect_congr rfl
  intro y _
  unfold plus minus
  ring

theorem energy_split (f : Cube (n+1) → ℝ) :
    energy f = energy (plus f) + energy (minus f) + 𝔼 x, minus f x ^ 2 := by
  unfold energy
  rw [Fin.sum_univ_succ,add_comm,← sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [halves,← expect_add_distrib]
    apply expect_congr rfl
    intro x _
    simp only [flip_succ,plus,minus]
    ring
  · rw [halves]
    apply expect_congr rfl
    intro x _
    simp only [flip_zero,Bool.not_true,Bool.not_false,minus]
    ring

lemma odd_mean {f : Cube n → ℝ} (h : ∀ x, f (rev x) = -f x) : (𝔼 x, f x) = 0 := by
  have hi : Function.Involutive (rev (n:=n)) := by intro x; ext i; simp [rev]
  have he := Fintype.expect_equiv (Equiv.mk rev rev hi hi) (fun x => -f x) f
    (fun x => (h x).symm)
  rw [expect_neg_distrib] at he
  linarith

theorem poincare (f : Cube n → ℝ) :
    variance f ≤ energy f ∧ ((∀ x, f (rev x) = f x) → 2 * variance f ≤ energy f) := by
  induction n with
  | zero =>
    have he : f = fun _ => f (fun _ => true) := funext fun _ => congrArg f (Subsingleton.elim _ _)
    rw [he]
    simp [variance,energy]
  | succ n ih =>
    rw [variance_split,energy_split]
    have hp := (ih (plus f)).1
    have hm := (ih (minus f)).1
    constructor
    · have hn : 0 ≤ energy (minus f) := sum_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _
      linarith
    intro h
    have he (x : Cube n) : f (join false (rev x)) = f (join true x) := by
      simpa only [rev_join,Bool.not_true] using h (join true x)
    have ho (x : Cube n) : f (join true (rev x)) = f (join false x) := by
      simpa only [rev_join,Bool.not_false] using h (join false x)
    have hg := (ih (plus f)).2 (by intro x; unfold plus; rw [he,ho,add_comm])
    have hh : (𝔼 x, minus f x) = 0 := odd_mean (by intro x; unfold minus; rw [he,ho]; ring)
    unfold variance at hm
    rw [hh] at hm
    linarith

end Parity

open Parity Lower

theorem sharpKhintchine {n : ℕ} (v : Fin n → ℝ) :
    Real.sqrt (∑ i, v i ^ 2) ≤ Real.sqrt 2 * 𝔼 ε, |rademacherSum v ε| := by
  have hr (ε : Cube n) : rademacherSum v ε = ∑ i, sign (ε i) * v i := by
    unfold rademacherSum
    apply sum_congr rfl
    intro i _
    cases ε i <;> simp [sign]
  have he : (𝔼 ε : Cube n, (rademacherSum v ε)^2) = ∑ i, (v i)^2 := by
    simp only [hr, sq, sum_mul, mul_sum, expect_sum_comm]
    apply sum_congr rfl
    intro i _
    have hs (j : Fin n) : (𝔼 ε : Cube n, sign (ε j) * v j * (sign (ε i) * v i)) =
        (if j = i then 1 else 0) * (v i * v j) := by
      rw [← sign_pair, expect_mul]
      apply expect_congr rfl
      intro ε _
      ring
    simp [hs,ite_mul]

  let f := fun ε => |rademacherSum v ε|
  have even (x : Cube n) : f (rev x) = f x := by
    have h : rademacherSum v (rev x) = -rademacherSum v x := by
      rw [hr,hr,← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      cases he' : x i <;> simp [rev,he',sign]
    simp [f,h]
  have hd (i : Fin n) (x : Cube n) : ((f x - f (Parity.flip x i))/2)^2 ≤ v i ^ 2 := by
    have h : rademacherSum v x - rademacherSum v (Parity.flip x i) =
        2*sign (x i)*v i := by
      rw [hr,hr,← sum_sub_distrib,sum_eq_single i]
      · cases hx : x i <;> simp [Parity.flip,hx,sign] <;> ring
      · intro j _ hj; simp [Parity.flip,hj]
      · simp
    have hh := abs_abs_sub_abs_le_abs_sub (rademacherSum v x) (rademacherSum v (Parity.flip x i))
    rw [h,abs_mul,abs_mul,show |sign (x i)| = 1 by cases x i <;> simp [sign],
      mul_one,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
    apply sq_le_sq.mpr
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    unfold f
    linarith
  have hb : energy f ≤ ∑ i, v i ^ 2 :=
    sum_le_sum fun i _ => expect_le univ_nonempty (fun x _ => hd i x)
  have hv := ((poincare f).2 even).trans hb
  simp only [variance,f,sq_abs,he] at hv
  have h0 : 0 ≤ 𝔼 ε, |rademacherSum v ε| := expect_nonneg fun _ _ => abs_nonneg _
  rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by norm_num)]
  exact ⟨by positivity,by linarith⟩

end SharpMetricCotype.Price
