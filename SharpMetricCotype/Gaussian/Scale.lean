import SharpMetricCotype.Gaussian.Score
noncomputable section
open Finset Real MeasureTheory
open scoped BigOperators Topology
namespace SharpMetricCotype.Gaussian
open Endpoint
variable {I : Type} [Fintype I] {J : Type} [Fintype J] {τ L r s t δ η n : ℝ}


structure Setup (I J : Type) [Fintype I] [Fintype J] (n L η δ : ℝ)
    (S : J → ℕ) (T R : J → ℝ) : Prop where
  dim : (Fintype.card I:ℝ) ≤ 2*n
  depth : (Fintype.card J:ℝ) ≤ L
  large : 65536 ≤ L
  log : 4*n ≤ exp L
  pos : 1 ≤ n
  eta : η ∈ Set.Ioc (0:ℝ) 1
  step : δ ∈ Set.Ioc (0:ℝ) 1
  small : 1/n ≤ η*δ
  places : ∀ j, 1 ≤ S j ∧ S j ≤ Fintype.card I
  radius : ∀ j, T j ∈ Set.Ioc (0:ℝ) 1
  spread : ∀ j, 1 ≤ R j
  scale : ∀ j, L^5*R j/(η*T j^2) ≤ √(S j:ℝ)

def a (L η : ℝ) := 8*η/L^5
def b (L η δ : ℝ) := 1024*η*δ/L^4
def D (L τ : ℝ) := L^2/τ
def overhead (L η δ : ℝ) := (2+L/90)*b L η δ

variable {S : J → ℕ} {T R : J → ℝ}
namespace Setup
variable (h : Setup I J n L η δ S T R)
include h

lemma lp : 0 < L := by linarith [h.large]
lemma rp (j : J) : 0 < R j := by linarith [h.spread j]
lemma sp (j : J) : 0 < √(S j:ℝ) :=
  Real.sqrt_pos_of_pos (by exact_mod_cast (h.places j).1)
lemma ap : 0 < a L η := by
  have := h.eta.1;have := h.lp;unfold a;positivity
lemma bp : 0 < b L η δ := by
  have := h.eta.1;have := h.step.1;have := h.lp;unfold b;positivity

lemma family (j : J) : Nonempty (Score I (S j) L (T j)) := by
  have hs := h.places j
  cases e : S j with
  | zero => omega
  | succ k =>
    exact scores (I := I) (k := k) (by omega) (h.radius j).1 (by linarith [h.large])
      (by linarith [h.dim,h.log,h.pos])

lemma base (j : J) (p : Score I (S j) L (T j)) (w : I → ℝ) :
    R j*size (p.G w) ≤ a L η := by
  have hl := h.lp
  have hr := h.rp j
  have hs := h.sp j
  obtain ⟨ht,ht'⟩ := h.radius j
  have he := h.eta.1
  have hh := (div_le_iff₀ (by positivity)).mp (h.scale j)
  refine (mul_le_mul_of_nonneg_left (p.two w) hr.le).trans ?_
  have hu := mul_le_of_le_one_right ht.le ht'
  have hu' := mul_le_mul_of_nonneg_left (show T j^2 ≤ T j by nlinarith) (mul_pos hs he).le
  unfold a
  field_simp
  nlinarith only [hh,hu']

lemma swing (j : J) (p : Score I (S j) L (T j)) (w v : I → ℝ) (hv : ‖v‖ ≤ δ) :
    R j*size (p.G (w+v)-p.G w) ≤ b L η δ := by
  have hl := h.lp
  have hr := h.rp j
  have hs := h.sp j
  have ht := (h.radius j).1
  have he := h.eta.1
  have hh := (div_le_iff₀ (by positivity)).mp (h.scale j)
  refine (mul_le_mul_of_nonneg_left ((p.lip w v).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity))
      (by positivity))) hr.le).trans ?_
  unfold b
  have hd := h.step.1
  field_simp
  nlinarith only [hh,mul_le_mul_of_nonneg_right hh hd.le]

lemma narrow :
    (Fintype.card J:ℝ)*(L/90*(a L η + b L η δ)+2*a L η) ≤ 1 := by
  have hl := h.lp
  have ha := h.ap
  have hb := h.bp
  refine (mul_le_mul_of_nonneg_right h.depth (by positivity)).trans ?_
  have hu : η*δ ≤ 1 := (mul_le_of_le_one_right h.eta.1.le h.step.2).trans h.eta.2
  have hl' : 1 ≤ L := by linarith [h.large]
  have hpow := pow_le_pow_right₀ hl' (show 2 ≤ 4 by norm_num)
  unfold a b
  field_simp
  nlinarith only [hpow,h.large,mul_le_mul_of_nonneg_right hu (sq_nonneg L),
    mul_le_mul_of_nonneg_right h.eta.2 hl.le,h.eta.2,
    mul_le_mul_of_nonneg_right h.large hl.le]
end Setup

end SharpMetricCotype.Gaussian
