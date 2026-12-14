module

public import SharpMetricCotype.FiniteModel
public import SharpMetricCotype.Lower

@[expose] public section
/-! The cyclic maximum metric and the two kinds of displacement. -/
noncomputable section
namespace SharpMetricCotype.Lower
open Finset Enflo
variable {n m : ℕ} [NeZero m] {q : ℝ}

def cyc (x : ZMod m) := min x.val (m-x.val)
def cyclic (x y : Torus n m) : ℝ := ↑(univ.sup fun i => cyc (x i - y i))

theorem cyc_pos {a : ZMod m} (ha : a ≠ 0) : 1 ≤ cyc a := by
  have := a.val_lt
  have := mt (ZMod.val_eq_zero a).mp ha
  unfold cyc
  omega

theorem cyc_neg (a : ZMod m) : cyc (-a) = cyc a := by
  by_cases h : a = 0
  · simp [h]
  have : NeZero a := ⟨h⟩
  unfold cyc
  rw [ZMod.val_neg_of_ne_zero]
  have := a.val_lt
  omega

theorem cyc_add (a b : ZMod m) : cyc (a+b) ≤ cyc a + cyc b := by
  unfold cyc
  have := a.val_lt
  have := b.val_lt
  rw [ZMod.val_add]
  by_cases h : a.val+b.val < m
  · rw [Nat.mod_eq_of_lt h]
    omega
  rw [Nat.mod_eq_sub_mod (by omega : m ≤ a.val+b.val),
    Nat.mod_eq_of_lt (by omega : a.val+b.val-m < m)]
  omega

omit [NeZero m] in
theorem cyclic_nn (x y : Torus n m) : 0 ≤ cyclic x y := by unfold cyclic; positivity

theorem cyclic_sep (x y : Torus n m) (h : x ≠ y) : 1 ≤ cyclic x y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  unfold cyclic
  exact_mod_cast (cyc_pos (sub_ne_zero.mpr hi)).trans
    (le_sup (f := fun j => cyc (x j-y j)) (mem_univ i))

theorem cyclic_triangle (x y z : Torus n m) :
    cyclic x z ≤ cyclic x y + cyclic y z := by
  unfold cyclic
  rw [← Nat.cast_add, Nat.cast_le]
  apply Finset.sup_le
  intro i hi
  have h := cyc_add (x i-y i) (y i-z i)
  rw [sub_add_sub_cancel] at h
  exact h.trans (Nat.add_le_add (le_sup (f := fun j => cyc (x j-y j)) hi)
    (le_sup (f := fun j => cyc (y j-z j)) hi))

theorem detect (x y : Torus n m) : Detected cyclic x y (cyclic x y) := by
  have hs (i j : Torus n m) : cyclic j i = cyclic i j := by
    unfold cyclic
    congr 1
    apply sup_congr rfl
    intro k _
    rw [← neg_sub, cyc_neg]
  have h0 : cyclic y y = 0 := by simp [cyclic,cyc]
  refine ⟨le_rfl,fun i => min (cyclic i y) (cyclic x y), fun i =>
    ⟨le_min (cyclic_nn _ _) (cyclic_nn _ _), min_le_right _ _⟩, ?_,
    min_self _, by dsimp; rw [h0,min_eq_left (cyclic_nn _ _)]⟩
  intro i j
  have h1 := cyclic_triangle i j y
  have h2 := cyclic_triangle j i y
  rw [hs i j] at h2
  have h3 := cyclic_nn i j
  rw [abs_le]
  constructor <;> grind

theorem short_dist (hn : 0 < n) (hm : 2 ∣ m) (x : Torus n m) (ε : Cube n) :
    cyclic (x + step m ε) x = 1 := by
  have hm0 := NeZero.pos m
  have : Fact (1 < m) := ⟨by omega⟩
  have ho : cyc (1 : ZMod m) = 1 := by unfold cyc; rw [ZMod.val_one]; omega
  have he (i : Fin n) : cyc ((x + step m ε) i - x i) = 1 := by
    simp only [Pi.add_apply, add_sub_cancel_left, step]
    split <;> simp [cyc_neg,ho]
  unfold cyclic
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  simp only [he, Finset.sup_const univ_nonempty, Nat.cast_one]

theorem long_dist (hm : 2 ∣ m) (x : Torus n m) (i : Fin n) :
    cyclic (x + axis m i) x = m / (2:ℝ) := by
  have hm0 := NeZero.pos m
  have h : univ.sup (fun j => cyc ((x+axis m i) j - x j)) = m/2 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro j _
      unfold cyc
      omega
    apply le_trans _ (le_sup (f := fun j => cyc ((x+axis m i) j - x j)) (mem_univ i))
    simp only [Pi.add_apply, add_sub_cancel_left, axis, Pi.single_eq_same, cyc,
      ZMod.val_natCast_of_lt (by omega : m/2 < m)]
    omega
  unfold cyclic
  rw [h, eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
  exact_mod_cast (by omega : m/2*2 = m)

theorem scale_pos (hq : 2 < q) : 0 < scale (1-2/q) := by
  let x : Torus 1 2 := step 2 (fun _ => true)
  let y : Torus 1 2 := 0
  have h : cyclic x y = 1 := by
    simpa [x,y] using short_dist (n := 1) (m := 2) (by decide) dvd_rfl 0 (fun _ => true)
  have hn : x ≠ y := by
    intro he
    rw [he] at h
    simp [cyclic,cyc] at h
  have hs : ∑ i, (delta x - delta y) i = 0 := by simp [sum_sub_distrib,delta_sum]
  have hq' : 0 < q := by linarith
  have ha : 0 < 1-2/q := sub_pos.mpr ((div_lt_one hq').mpr hq)
  have hb : 1-2/q < 1 := sub_lt_self _ (by positivity)
  have hp : 0 < W cyclic (1-2/q) (delta x - delta y) := by
    refine lt_of_le_of_ne (W_nn cyclic_nn _ _) ?_
    intro he
    have he' := (W_definite cyclic_nn cyclic_sep ha hb hs).mp he.symm
    have hx := congrFun he' x
    simp [delta,hn] at hx
  rwa [W_delta cyclic_nn (by rw [h]; norm_num) (detect x y), h, Real.one_rpow, one_mul] at hp

end SharpMetricCotype.Lower
