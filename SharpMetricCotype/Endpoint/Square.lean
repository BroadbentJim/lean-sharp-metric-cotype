import SharpMetricCotype.Endpoint.BoxLift

/-! The boundary of a lattice square, parameterised by ZMod (4*b).
The unscaled coordinates lie between 0 and b. -/
noncomputable section
open Finset Enflo
open scoped BigOperators
namespace SharpMetricCotype.Endpoint

set_option maxHeartbeats 900000
namespace Square
open SharpMetricCotype.Endpoint.Lattice Observation
abbrev Site (b : ℕ) := ↥(Icc (0:ℤ) b)
abbrev Idx (n : ℕ) := Fin n × Bool
abbrev Grid (n b : ℕ) := Idx n → Site b

def clip (b : ℕ) (x : ℤ) : Site b := ⟨max 0 (min b x),by rw [mem_Icc];omega⟩
def box (n b : ℕ) : Box (Grid n b) (Idx n) where
  z x i := (x i).val
  back v i := clip b (v i)
  contract x y := by
    rw [dist_pi_le_iff dist_nonneg]
    intro i
    refine le_trans ?_ (dist_le_pi_dist (fun i => (x i).val) y i)
    rw [Int.dist_eq',Int.dist_eq']
    have h := mem_Icc.mp (x i).property
    exact_mod_cast (show |(x i).val - (clip b (y i)).val| ≤ |(x i).val-y i| by
      have ha := abs_le.mp (le_refl |(x i).val-y i|)
      rw [abs_le]
      simp only [clip]
      omega)

def corner (b : ℕ) (t : ℕ) (j : Bool) : Site b :=
  if j then clip b (min t (3*(b:ℤ)-t)) else clip b (min ((t:ℤ)-b) (4*(b:ℤ)-t))

variable {n b : ℕ} [NeZero (4*b)]

def code (x : Torus n (4*b)) : Grid n b := fun i => corner b (x i.1).val i.2

lemma forward (x : ZMod (4*b)) (j : Bool) :
    |(corner b (x+1).val j).val - (corner b x.val j).val| ≤ 1 := by
  have hb := NeZero.pos (4*b)
  have hx := x.val_lt
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega : 1 < 4*b)]
  by_cases h : x.val+1 < 4*b
  · rw [Nat.mod_eq_of_lt h]
    cases j <;> simp only [corner,clip,Bool.false_eq_true,ite_false,ite_true,abs_le] <;> omega
  rw [Nat.mod_eq_sub_mod (by omega : 4*b ≤ x.val+1),
    Nat.mod_eq_of_lt (by omega : x.val+1-4*b < 4*b)]
  cases j <;> simp only [corner,clip,Bool.false_eq_true,ite_false,ite_true,abs_le] <;> omega

lemma local_step (x : ZMod (4*b)) (j : Bool) (σ : Option Bool) :
    |(corner b (x+inc (4*b) σ).val j).val - (corner b x.val j).val| ≤ 1 := by
  rcases σ with _|(_|_)
  · simp [inc]
  · rw [abs_sub_comm]
    have he := forward (x + (-1)) j
    rw [add_assoc,neg_add_cancel,add_zero] at he
    exact he
  exact forward x j

lemma short (x : Torus n (4*b)) (u : Fin n → Option Bool) :
    (box n b).d (code (x+ternary (4*b) u)) (code x) ≤ 1 := by
  rw [Box.d,dist_pi_le_iff zero_le_one]
  intro i
  rw [Int.dist_eq']
  exact_mod_cast local_step (x i.1) i.2 (u i.1)

lemma opp (x : ZMod (4*b)) :
    ∃ j, |(corner b x.val j).val - (corner b (x+↑(4*b/2 : ℕ)).val j).val| = b := by
  have hb := NeZero.pos (4*b)
  have hx := x.val_lt
  rw [ZMod.val_add,ZMod.val_natCast_of_lt (by omega : 4*b/2 < 4*b)]
  suffices ∀ u : ℕ, u < 4*b → (u = x.val+2*b ∨ u+2*b = x.val) →
      ∃ j, |(corner b x.val j).val - (corner b u j).val| = b by
    apply this _ (Nat.mod_lt _ hb)
    by_cases h : x.val+4*b/2 < 4*b
    · rw [Nat.mod_eq_of_lt h];omega
    rw [Nat.mod_eq_sub_mod (by omega : 4*b ≤ x.val+4*b/2),
      Nat.mod_eq_of_lt (by omega : x.val+4*b/2-4*b < 4*b)]
    omega
  intro u hlt hu
  by_cases h : x.val ≤ b ∨ (2*b ≤ x.val ∧ x.val ≤ 3*b)
  · refine ⟨false,?_⟩
    simp only [corner,clip,Bool.false_eq_true,ite_false]
    rw [abs_eq (by omega : 0 ≤ (b:ℤ))]; omega
  refine ⟨true,?_⟩
  simp only [corner,clip,ite_true]
  rw [abs_eq (by omega : 0 ≤ (b:ℤ))]
  simp only [min_def,max_def];split_ifs <;> omega

end Square

end SharpMetricCotype.Endpoint
