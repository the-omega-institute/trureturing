/- GID: D5/S3/QuadraticForms/PositiveCollisionGram
   generality: I
   mirror-B: D5/B/S3/QuadraticForms/PositiveCollisionGram
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact Householder positive Gram rotation and categorical collision normalization with literal mask and rank. -/
import D5.S3.QuadraticForms.RationalGramAnchor
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Matrix
open scoped Matrix
set_option autoImplicit false

namespace D5.S3.QuadraticForms.PositiveCollisionGram

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {ι α : Type*} [Fintype ι] [Fintype α]

def reflect (w x : α → K) : α → K :=
  x - (2 * (w ⬝ᵥ x) / (w ⬝ᵥ w)) • w

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem reflect_dot (w x y : α → K) (hw : w ⬝ᵥ w ≠ 0) :
    reflect w x ⬝ᵥ reflect w y = x ⬝ᵥ y := by
  simp only [reflect, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  rw [dotProduct_comm x w]
  field_simp
  ring

theorem dot_self_nonneg (x : α → K) : 0 ≤ x ⬝ᵥ x := by
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

theorem dot_self_eq_zero (x : α → K) (h : x ⬝ᵥ x = 0) : x = 0 := by
  ext i
  have hi := Finset.single_le_sum (f := fun j => x j * x j)
    (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  change x i * x i ≤ x ⬝ᵥ x at hi
  rw [h] at hi
  exact mul_self_eq_zero.mp (le_antisymm hi (mul_self_nonneg _))

theorem reflect_unit_to_unit (x z : α → K) (hx : x ⬝ᵥ x = 1)
    (hz : z ⬝ᵥ z = 1) (hn : x ≠ z) : reflect (x-z) x = z := by
  have hd : (x-z) ⬝ᵥ (x-z) ≠ 0 := by
    intro h
    exact hn (sub_eq_zero.mp (dot_self_eq_zero _ h))
  have he : 2 * ((x-z) ⬝ᵥ x) = (x-z) ⬝ᵥ (x-z) := by
    simp only [sub_dotProduct, dotProduct_sub, hx, hz]
    rw [dotProduct_comm x z]
    ring
  simp only [reflect, he, div_self hd, one_smul]
  abel

def rotate (x z v : α → K) : α → K :=
  if x = z then v else reflect (x-z) v

theorem rotate_dot (x z v w : α → K) :
    rotate x z v ⬝ᵥ rotate x z w = v ⬝ᵥ w := by
  by_cases h : x = z
  · simp [rotate, h]
  · simp only [rotate, h, ite_false]
    apply reflect_dot
    intro hz
    exact h (sub_eq_zero.mp (dot_self_eq_zero _ hz))

theorem rotate_axis (x z : α → K) (hx : x ⬝ᵥ x = 1)
    (hz : z ⬝ᵥ z = 1) : rotate x z x = z := by
  by_cases h : x = z
  · simp [rotate, h]
  · simpa [rotate, h] using reflect_unit_to_unit x z hx hz h

theorem reflect_linear (w x y : α → K) (a b : K) :
    reflect w (a • x + b • y) = a • reflect w x + b • reflect w y := by
  ext j
  simp only [reflect, dotProduct_add, dotProduct_smul, smul_eq_mul,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
  ring

theorem rotate_linear (x z v w : α → K) (a b : K) :
    rotate x z (a • v + b • w) = a • rotate x z v + b • rotate x z w := by
  by_cases h : x = z
  · simp [rotate, h]
  · simpa [rotate, h] using reflect_linear (x-z) v w a b

theorem unit_coord (x : α → K) (hx : x ⬝ᵥ x = 1) (i : α) :
    -1 ≤ x i ∧ x i ≤ 1 := by
  have hi := Finset.single_le_sum (f := fun j => x j * x j)
    (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  change x i * x i ≤ x ⬝ᵥ x at hi
  rw [hx] at hi
  constructor
  · by_contra! h
    have hh := mul_lt_mul_of_pos_right h (show 0 < -x i by linarith)
    nlinarith
  · by_contra! h
    have hh := mul_lt_mul_of_pos_right h (show 0 < x i by linarith)
    nlinarith

def gram (V : ι → α → K) : Matrix ι ι K := fun i j => V i ⬝ᵥ V j

omit [Fintype ι] in
theorem gram_rotate (x z : α → K) (V : ι → α → K) :
    gram (fun i => rotate x z (V i)) = gram V := by
  ext i j
  exact rotate_dot x z (V i) (V j)

omit [Fintype ι] in
theorem cone_positive (x z : α → K) (hx : x ⬝ᵥ x = 1)
    (hz : z ⬝ᵥ z = 1) (c : K) (_hc : 0 < c) (hzpos : ∀ j, c < z j)
    (a b : ι → K) (U : ι → α → K)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 ≤ b i ∧ b i < a i * c)
    (hu : ∀ i, U i ⬝ᵥ U i = 1) :
    ∀ i j, 0 < rotate x z (a i • x + b i • U i) j := by
  intro i j
  rw [rotate_linear, rotate_axis x z hx hz]
  have hunit : rotate x z (U i) ⬝ᵥ rotate x z (U i) = 1 := by
    rw [rotate_dot, hu]
  have hlow := (unit_coord _ hunit j).1
  have h1 := mul_lt_mul_of_pos_left (hzpos j) (ha i)
  have h2 := mul_le_mul_of_nonneg_left hlow (hb i).1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [(hb i).2]


/-- Exact rational stereographic positive axis, in dimension n+1. -/
def positiveAxis (n : ℕ) (L : K) : Fin (n+1) → K :=
  Fin.cases ((L^2 - n) / (L^2+n)) (fun _ => 2*L / (L^2+n))

theorem positiveAxis_unit (n : ℕ) (L : K) (hL : 1 < L) :
    positiveAxis n L ⬝ᵥ positiveAxis n L = 1 := by
  have hd : L^2 + (n:K) ≠ 0 := by positivity
  simp [dotProduct, positiveAxis, Fin.sum_univ_succ, Finset.sum_const, nsmul_eq_mul]
  field_simp
  ring

theorem positiveAxis_lower (n : ℕ) (L : K) (hL : 1 < L)
    (hn : (n:K)+1 ≤ (L-1)^2) (j : Fin (n+1)) :
    1/L < positiveAxis n L j := by
  have hLp : 0 < L := by linarith
  have hd : 0 < L^2 + (n:K) := by positivity
  have hsmall : (n:K) < L^2 := by nlinarith
  have hnum : 2*L ≤ L^2 - (n:K) := by nlinarith
  refine Fin.cases ?_ (fun k => ?_) j
  · simp only [positiveAxis, Fin.cases_zero]
    rw [div_lt_div_iff₀ hLp hd]
    have h := mul_le_mul_of_nonneg_right hnum hLp.le
    nlinarith
  · simp only [positiveAxis, Fin.cases_succ]
    rw [div_lt_div_iff₀ hLp hd]
    nlinarith

def uniformAxis (m : K) : α → K := fun _ => 1/m

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem uniformAxis_unit (m : K) (hm : m ≠ 0)
    (hc : (Fintype.card α : K) = m^2) :
    (uniformAxis (α:=α) m) ⬝ᵥ uniformAxis m = 1 := by
  simp [uniformAxis, dotProduct, Finset.sum_const, nsmul_eq_mul, hc]
  field_simp

theorem uniformAxis_orth_sum (m : K) (hm : m ≠ 0) (u : α → K)
    (hu : (uniformAxis m) ⬝ᵥ u = 0) :
    ∑ j, u j = 0 := by
  simp only [uniformAxis, dotProduct, ← Finset.mul_sum] at hu
  exact (mul_eq_zero.mp hu).resolve_left (one_div_ne_zero hm)

def rowScale (a : ι → K) (V : ι → α → K) : ι → α → K :=
  fun i => a i • V i

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] in
theorem gram_rowScale (a : ι → K) (V : ι → α → K) (i j : ι) :
    gram (rowScale a V) i j = a i * gram V i j * a j := by
  simp only [gram, rowScale, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

def collision (m : K) (a : ι → K) (V : ι → α → K) : ι → α → K :=
  rowScale (fun i => 1/(m*a i)) V

omit [Fintype ι] in
theorem uniform_stochastic (m : K) (hm : 0 < m)
    (hc : (Fintype.card α : K) = m^2)
    (a b : ι → K) (U : ι → α → K)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 ≤ b i ∧ b i < a i/m)
    (hu : ∀ i, U i ⬝ᵥ U i = 1)
    (ho : ∀ i, uniformAxis m ⬝ᵥ U i = 0) :
    let P := collision m a (fun i => a i • uniformAxis m + b i • U i)
    (∀ i j, 0 < P i j) ∧ (∀ i, ∑ j, P i j = 1) := by
  dsimp only
  constructor
  · intro i j
    simp only [collision, rowScale, Pi.smul_apply, Pi.add_apply, smul_eq_mul, uniformAxis]
    apply mul_pos (one_div_pos.mpr (mul_pos hm (ha i)))
    have hh := (unit_coord _ (hu i) j).1
    have h2 := mul_le_mul_of_nonneg_left hh (hb i).1
    have he := (hb i).2
    rw [div_eq_mul_one_div] at he
    linarith
  · intro i
    have hs := uniformAxis_orth_sum m hm.ne' (U i) (ho i)
    simp only [collision, rowScale, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs,
      mul_zero, add_zero]
    simp [uniformAxis, Finset.sum_const, nsmul_eq_mul, hc]
    field_simp [(ha i).ne']

theorem alphabet_lower_bound (q : α → K) (D : K) (hD : 0 < D)
    (hs : ∑ j, q j = 1) (hn : q ⬝ᵥ q = 1/D) :
    D ≤ (Fintype.card α : K) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ q (fun _ => (1:K))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hs, one_pow] at h
  have hq : ∑ i, q i ^ 2 = 1/D := by simpa [dotProduct, pow_two] using hn
  rw [hq] at h
  have hh := mul_le_mul_of_nonneg_right h hD.le
  field_simp at hh
  simpa using hh


omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] in
theorem gram_eq_mul (V : Matrix ι α K) :
    gram V = V * V.transpose := by
  ext i j
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem gram_rank_le (V : Matrix ι α K) : (gram V).rank ≤ Fintype.card α := by
  rw [gram_eq_mul]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

theorem gram_psd (V : Matrix ι α ℝ) : (gram V).PosSemidef := by
  rw [gram_eq_mul]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (V : Matrix ι α ℝ)

/-- Factor witness with exact number of columns, over the chosen ordered field. -/
def PositiveFactor (G : Matrix ι ι K) (d : ℕ) : Prop :=
  ∃ V : ι → Fin d → K, gram V = G ∧ ∀ i j, 0 < V i j

omit [IsStrictOrderedRing K] in
theorem positiveFactor_rank_lower (G : Matrix ι ι K) (d : ℕ)
    (h : PositiveFactor G d) : G.rank ≤ d := by
  obtain ⟨V, hV, _⟩ := h
  rw [← hV]
  simpa using gram_rank_le (show Matrix ι (Fin d) K from V)

omit [Fintype ι] in
/-- The entire conical Gram has a positive factor in its original dimension,
not by adding columns. This applies over both real and rational fields. -/
theorem cone_factor (n : ℕ) (L : K) (hL : 1 < L)
    (hn : (n:K)+1 ≤ (L-1)^2)
    (x : Fin (n+1) → K) (hx : x ⬝ᵥ x = 1)
    (a b : ι → K) (U : ι → Fin (n+1) → K)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 ≤ b i ∧ b i < a i / L)
    (hu : ∀ i, U i ⬝ᵥ U i = 1) :
    PositiveFactor (gram (fun i => a i • x + b i • U i)) (n+1) := by
  let z : Fin (n+1) → K := positiveAxis n L
  refine ⟨fun i => rotate x z (a i • x + b i • U i), gram_rotate _ _ _, ?_⟩
  apply cone_positive x z hx (positiveAxis_unit n L hL) (1/L)
    (one_div_pos.mpr (by linarith)) (positiveAxis_lower n L hL hn) a b U ha
  · intro i
    obtain ⟨h0, h1⟩ := hb i
    rw [div_eq_mul_one_div] at h1
    exact ⟨h0, h1⟩
  · exact hu

theorem cone_factor_minimal (n : ℕ) (L : K) (hL : 1 < L)
    (hn : (n:K)+1 ≤ (L-1)^2)
    (x : Fin (n+1) → K) (hx : x ⬝ᵥ x = 1)
    (a b : ι → K) (U : ι → Fin (n+1) → K)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 ≤ b i ∧ b i < a i/L)
    (hu : ∀ i, U i ⬝ᵥ U i = 1)
    (hr : (gram (fun i => a i • x + b i • U i)).rank = n+1) :
    PositiveFactor (gram (fun i => a i • x + b i • U i)) (n+1) ∧
      ∀ d, PositiveFactor (gram (fun i => a i • x + b i • U i)) d → n+1 ≤ d := by
  refine ⟨cone_factor n L hL hn x hx a b U ha hb hu, ?_⟩
  intro d hd
  simpa [hr] using positiveFactor_rank_lower _ d hd

/-- The actual full collision Gram is a diagonal congruence, with no new
coordinate constraints. -/
def rescale (s : ι → K) (G : Matrix ι ι K) : Matrix ι ι K :=
  fun i j => s i * G i j * s j

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem rescale_matrix [DecidableEq ι] (s : ι → K) (G : Matrix ι ι K) :
    rescale s G = diagonal s * G * diagonal s := by
  ext i j
  simp [rescale, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem rescale_rank [DecidableEq ι] (s : ι → K) (G : Matrix ι ι K)
    (hs : ∀ i, s i ≠ 0) : (rescale s G).rank = G.rank := by
  rw [rescale_matrix]
  have hd : (diagonal s).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hs i)
  rw [Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hd,
    Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hd]

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] in
theorem rescale_inverse (s : ι → K) (G : Matrix ι ι K) (hs : ∀ i, s i ≠ 0) :
    rescale (fun i => (s i)⁻¹) (rescale s G) = G := by
  ext i j
  simp only [rescale]
  field_simp [hs i, hs j]

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] in
theorem rescale_mask_iff (s : ι → K) (G H : Matrix ι ι K) (hs : ∀ i, s i ≠ 0)
    (mask : ι → ι → Prop) :
    (∀ i j, mask i j → rescale s G i j = rescale s H i j) ↔
      (∀ i j, mask i j → G i j = H i j) := by
  constructor
  · intro h i j hij
    exact mul_left_cancel₀ (hs i) (mul_right_cancel₀ (hs j) (h i j hij))
  · intro h i j hij
    simp [rescale, h i j hij]

theorem rescale_psd_iff [DecidableEq ι] (s : ι → ℝ) (G : Matrix ι ι ℝ)
    (hs : ∀ i, s i ≠ 0) : (rescale s G).PosSemidef ↔ G.PosSemidef := by
  have hd (q : ι → ℝ) : (diagonal q).conjTranspose = diagonal q := by simp
  constructor
  · intro h
    have h' := h.conjTranspose_mul_mul_same (diagonal (fun i => (s i)⁻¹))
    rw [hd, ← rescale_matrix, rescale_inverse s G hs] at h'
    exact h'
  · intro h
    rw [rescale_matrix]
    simpa only [hd] using h.conjTranspose_mul_mul_same (diagonal s)

/-- Actual protected unit-anchor augmentation commutes with rank-preserving
collision scaling, in both the real and rational field. -/
theorem anchor_rescale_rank [DecidableEq ι] (B : Matrix ι ι K)
    (d : ι → K) (hd : ∀ i, d i + 1 ≠ 0) (s : (Fin 1 ⊕ ι) → K)
    (hs : ∀ i, s i ≠ 0) :
    (rescale s (RationalGramAnchor.unitAttach B d)).rank = 1 + B.rank := by
  rw [rescale_rank _ _ hs, RationalGramAnchor.unitAttach_rank _ _ hd]

omit [Fintype ι] in
theorem rescale_positiveFactor (s : ι → K) (G : Matrix ι ι K)
    (hs : ∀ i, 0 < s i) (d : ℕ) :
    PositiveFactor G d → PositiveFactor (rescale s G) d := by
  rintro ⟨V, hV, hpos⟩
  refine ⟨rowScale s V, ?_, ?_⟩
  · ext i j
    rw [gram_rowScale, hV]
    rfl
  · intro i j
    exact mul_pos (hs i) (hpos i j)

omit [Fintype ι] in
theorem rescale_positiveFactor_iff (s : ι → K) (G : Matrix ι ι K)
    (hs : ∀ i, 0 < s i) (d : ℕ) :
    PositiveFactor (rescale s G) d ↔ PositiveFactor G d := by
  constructor
  · intro h
    have h' := rescale_positiveFactor (fun i => (s i)⁻¹) (rescale s G)
      (fun i => inv_pos.mpr (hs i)) d h
    rwa [rescale_inverse s G (fun i => (hs i).ne')] at h'
  · exact rescale_positiveFactor s G hs d


def StochasticFactor (G : Matrix ι ι K) (d : ℕ) : Prop :=
  ∃ V : ι → Fin d → K, gram V = G ∧ (∀ i j, 0 < V i j) ∧
    ∀ i, ∑ j, V i j = 1

omit [Fintype ι] in
theorem collision_factor (d : ℕ) (m : K) (hm : 0 < m) (hc : (d:K) = m^2)
    (x : Fin d → K) (hx : x ⬝ᵥ x = 1)
    (a b : ι → K) (U : ι → Fin d → K)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 ≤ b i ∧ b i < a i/m)
    (hu : ∀ i, U i ⬝ᵥ U i = 1)
    (ho : ∀ i, x ⬝ᵥ U i = 0) :
    StochasticFactor
      (rescale (fun i => 1/(m*a i)) (gram (fun i => a i • x + b i • U i))) d := by
  let w : Fin d → K := uniformAxis m
  have hw : w ⬝ᵥ w = 1 := uniformAxis_unit m hm.ne' (by simpa using hc)
  let U' := fun i => rotate x w (U i)
  have hU' : ∀ i, U' i ⬝ᵥ U' i = 1 := by
    intro i
    exact (rotate_dot _ _ _ _).trans (hu i)
  have hO' : ∀ i, w ⬝ᵥ U' i = 0 := by
    intro i
    rw [← rotate_axis x w hx hw]
    exact (rotate_dot _ _ _ _).trans (ho i)
  let V := collision m a (fun i => a i • w + b i • U' i)
  obtain ⟨hp, hs⟩ := uniform_stochastic m hm (by simpa using hc)
    a b U' ha hb hU' hO'
  refine ⟨V, ?_, hp, hs⟩
  have he : (fun i => a i • w + b i • U' i) =
      (fun i => rotate x w (a i • x + b i • U i)) := by
    funext i
    rw [rotate_linear, rotate_axis x w hx hw]
  ext i j
  change gram (rowScale _ _) i j = _
  rw [gram_rowScale, he, gram_rotate]
  rfl

omit [Fintype ι] in
theorem stochastic_minimum (G : Matrix ι ι K) (i : ι) (d : ℕ)
    (hD : (0:K) < d) (hd : G i i = 1/(d:K)) (hf : StochasticFactor G d) :
    StochasticFactor G d ∧ ∀ k, StochasticFactor G k → d ≤ k := by
  refine ⟨hf, ?_⟩
  intro k hk
  obtain ⟨V, hV, _, hs⟩ := hk
  have hnorm : V i ⬝ᵥ V i = 1/(d:K) := by
    change gram V i i = _
    rw [hV, hd]
  have h := alphabet_lower_bound (V i) (d:K) hD (hs i) hnorm
  exact_mod_cast (show (d:K) ≤ (k:K) by simpa using h)

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] in
theorem collision_anchor_diag (m : K) (hm : m ≠ 0) (d : ℕ)
    (hc : (d:K) = m^2) (x : Fin d → K) (hx : x ⬝ᵥ x = 1)
    (a b : ι → K) (U : ι → Fin d → K) (i : ι)
    (ha : a i = 1) (hb : b i = 0) :
    rescale (fun j => 1/(m*a j)) (gram (fun j => a j • x + b j • U j)) i i =
      1/(d:K) := by
  simp [rescale, gram, ha, hb, hx, hc]
  field_simp

omit [Fintype ι] in
theorem collision_factor_minimum (d : ℕ) (m : K) (hm : 0 < m) (hc : (d:K) = m^2)
    (x : Fin d → K) (hx : x ⬝ᵥ x = 1)
    (a b : ι → K) (U : ι → Fin d → K)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 ≤ b i ∧ b i < a i/m)
    (hu : ∀ i, U i ⬝ᵥ U i = 1) (ho : ∀ i, x ⬝ᵥ U i = 0)
    (i : ι) (hai : a i = 1) (hbi : b i = 0) :
    let G := rescale (fun j => 1/(m*a j)) (gram (fun j => a j • x + b j • U j))
    StochasticFactor G d ∧ ∀ k, StochasticFactor G k → d ≤ k := by
  apply stochastic_minimum _ i d
  · rw [hc]
    positivity
  · exact collision_anchor_diag m hm.ne' d hc x hx a b U i hai hbi
  · exact collision_factor d m hm hc x hx a b U ha hb hu ho


def GramFactor (G : Matrix ι ι K) (d : ℕ) : Prop :=
  ∃ V : ι → Fin d → K, gram V = G

omit [Fintype ι] in
/-- Extract a rational or real perpendicular coordinate from the actual
unit separated Gram block without extending the coefficient field. -/
theorem separated_factor_iff [DecidableEq ι] (B : Matrix ι ι K) (d : ℕ) :
    GramFactor (RationalGramAnchor.separated B) (d+1) ↔ GramFactor B d := by
  constructor
  · rintro ⟨V, hV⟩
    let x := V (Sum.inl 0)
    let z : Fin (d+1) → K := Pi.single 0 1
    have hx : x ⬝ᵥ x = 1 := by
      change gram V (Sum.inl 0) (Sum.inl 0) = 1
      rw [hV]
      simp [RationalGramAnchor.separated]
    have hz : z ⬝ᵥ z = 1 := by simp [z]
    let W := fun i => rotate x z (V (Sum.inr i))
    have hzero : ∀ i, W i 0 = 0 := by
      intro i
      have h := rotate_dot x z x (V (Sum.inr i))
      rw [rotate_axis x z hx hz] at h
      change z ⬝ᵥ W i = x ⬝ᵥ V (Sum.inr i) at h
      have hXZ : x ⬝ᵥ V (Sum.inr i) = 0 := by
        change gram V (Sum.inl 0) (Sum.inr i) = 0
        rw [hV]
        rfl
      rw [hXZ] at h
      simpa [z, single_dotProduct] using h
    refine ⟨fun i k => W i k.succ, ?_⟩
    ext i j
    have h := rotate_dot x z (V (Sum.inr i)) (V (Sum.inr j))
    change W i ⬝ᵥ W j = gram V (Sum.inr i) (Sum.inr j) at h
    rw [hV] at h
    change W i ⬝ᵥ W j = B i j at h
    simp only [dotProduct, Fin.sum_univ_succ, hzero, mul_zero, zero_add] at h
    exact h
  · rintro ⟨V, hV⟩
    let z : Fin (d+1) → K := Pi.single 0 1
    let W : (Fin 1 ⊕ ι) → Fin (d+1) → K :=
      Sum.elim (fun _ => z) (fun i => Fin.cases 0 (V i))
    refine ⟨W, ?_⟩
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have h : i = j := Subsingleton.elim _ _
        subst j
        simp [W, gram, z, RationalGramAnchor.separated]
      | inr j =>
        simp [W, gram, z, single_dotProduct, RationalGramAnchor.separated]
    | inr i =>
      cases j with
      | inl j =>
        simp [W, gram, z, dotProduct_single, RationalGramAnchor.separated]
      | inr j =>
        have h := congrFun (congrFun hV i) j
        simpa [W, gram, dotProduct, Fin.sum_univ_succ, RationalGramAnchor.separated] using h

omit [Fintype ι] in
theorem double_separated_factor_iff [DecidableEq ι] (B : Matrix ι ι K) (d : ℕ) :
    GramFactor (RationalGramAnchor.separated (RationalGramAnchor.separated B)) (d+2) ↔
      GramFactor B d := by
  rw [show d+2 = (d+1)+1 by omega, separated_factor_iff, separated_factor_iff]


variable {κ : Type*} [Fintype κ]

/-- Literal matrix-coordinate pullback, allowing exact reconstruction by a
left inverse. This transfers the separated-block theorem to any forced
coefficient-table realization with a left inverse. -/
def pushGram (T : Matrix κ ι K) (G : Matrix ι ι K) : Matrix κ κ K :=
  T * G * T.transpose

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype κ] in
theorem pushGram_gram (T : Matrix κ ι K) (d : ℕ) (V : Matrix ι (Fin d) K) :
    pushGram T (gram V) = gram (T * V) := by
  rw [gram_eq_mul V, gram_eq_mul (T*V), Matrix.transpose_mul]
  simp [pushGram, Matrix.mul_assoc]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem pushGram_left_inverse [DecidableEq ι] (T : Matrix κ ι K)
    (S : Matrix ι κ K) (h : S*T=1) (G : Matrix ι ι K) :
    pushGram S (pushGram T G) = G := by
  have ht : T.transpose * S.transpose = 1 := by
    rw [← Matrix.transpose_mul, h, Matrix.transpose_one]
  calc
    _ = (S*T) * G * (T.transpose * S.transpose) := by simp [pushGram, Matrix.mul_assoc]
    _ = G := by simp [h, ht]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem pushGram_factor_iff [DecidableEq ι] (T : Matrix κ ι K)
    (S : Matrix ι κ K) (h : S*T=1) (G : Matrix ι ι K) (d : ℕ) :
    GramFactor (pushGram T G) d ↔ GramFactor G d := by
  constructor
  · rintro ⟨V, hV⟩
    refine ⟨S * (show Matrix κ (Fin d) K from V), ?_⟩
    rw [← pushGram_gram S d (show Matrix κ (Fin d) K from V), hV,
      pushGram_left_inverse T S h G]
  · rintro ⟨V, hV⟩
    refine ⟨T * (show Matrix ι (Fin d) K from V), ?_⟩
    rw [← pushGram_gram T d (show Matrix ι (Fin d) K from V), hV]

theorem double_axis_factor_iff [DecidableEq ι]
    (T : Matrix κ (Fin 1 ⊕ Fin 1 ⊕ ι) K)
    (S : Matrix (Fin 1 ⊕ Fin 1 ⊕ ι) κ K) (h : S*T=1)
    (B : Matrix ι ι K) (d : ℕ) :
    GramFactor (pushGram T (RationalGramAnchor.separated (RationalGramAnchor.separated B)))
      (d+2) ↔ GramFactor B d := by
  rw [pushGram_factor_iff T S h, double_separated_factor_iff]


variable [DecidableEq ι]

def coneTable (a b : κ → K) (j : κ → Fin 1 ⊕ ι) :
    Matrix κ (Fin 1 ⊕ (Fin 1 ⊕ ι)) K :=
  fun v => Sum.elim (fun _ => a v) (fun k => if k = j v then b v else 0)

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype κ] in
theorem coneTable_row (a b : κ → K) (j : κ → Fin 1 ⊕ ι)
    (d : ℕ) (V : Matrix (Fin 1 ⊕ (Fin 1 ⊕ ι)) (Fin d) K) :
    (coneTable a b j * V : Matrix κ (Fin d) K) =
      (fun v => a v • V (Sum.inl 0) + b v • V (Sum.inr (j v))) := by
  ext v l
  simp [coneTable, Matrix.mul_apply, Fintype.sum_sum_type, Pi.smul_apply, smul_eq_mul,
    Finset.sum_ite_eq', ite_mul]

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] [DecidableEq ι] in
theorem double_separated_diag (B : Matrix ι ι K) (h : ∀ i, B i i = 1)
    (j : Fin 1 ⊕ (Fin 1 ⊕ ι)) :
    RationalGramAnchor.separated (RationalGramAnchor.separated B) j j = 1 := by
  cases j with
  | inl j => simp [RationalGramAnchor.separated]
  | inr j =>
    cases j with
    | inl j => simp [RationalGramAnchor.separated]
    | inr j => exact h j

/-- For the actual double separated unit Gram and an explicit left-invertible
common-axis coefficient table, the positive-factor dimension spectrum agrees
exactly with the arbitrary-factor spectrum of the input plus two. -/
theorem double_axis_positive_factor_iff
    (B : Matrix ι ι K) (hB : ∀ i, B i i = 1)
    (d : ℕ) (L : K) (hL : 1 < L) (hLd : (d:K)+2 ≤ (L-1)^2)
    (a b : κ → K) (j : κ → Fin 1 ⊕ ι)
    (ha : ∀ v, 0 < a v) (hb : ∀ v, 0 ≤ b v ∧ b v < a v/L)
    (S : Matrix (Fin 1 ⊕ (Fin 1 ⊕ ι)) κ K)
    (hS : S * coneTable a b j = 1) :
    PositiveFactor (pushGram (coneTable a b j)
      (RationalGramAnchor.separated (RationalGramAnchor.separated B))) (d+2)
      ↔ GramFactor B d := by
  constructor
  · rintro ⟨V, hV, _⟩
    exact (double_axis_factor_iff _ S hS B d).mp ⟨V, hV⟩
  · intro h
    obtain ⟨V, hV⟩ := (double_separated_factor_iff B d).mpr h
    let W : Matrix (Fin 1 ⊕ (Fin 1 ⊕ ι)) (Fin (d+2)) K := V
    have hx : W (Sum.inl 0) ⬝ᵥ W (Sum.inl 0) = 1 := by
      change gram V (Sum.inl 0) (Sum.inl 0) = 1
      rw [hV]
      exact double_separated_diag B hB _
    have hu : ∀ v, W (Sum.inr (j v)) ⬝ᵥ W (Sum.inr (j v)) = 1 := by
      intro v
      change gram V _ _ = 1
      rw [hV]
      exact double_separated_diag B hB _
    have he : pushGram (coneTable a b j)
        (RationalGramAnchor.separated (RationalGramAnchor.separated B)) =
          gram (fun v => a v • W (Sum.inl 0) + b v • W (Sum.inr (j v))) := by
      rw [← hV, pushGram_gram (coneTable a b j) (d+2) W, coneTable_row]
    rw [he]
    exact cone_factor (d+1) L hL (by push_cast; linarith) _ hx a b _ ha hb hu


omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq ι] in
theorem pushGram_rank_le (T : Matrix κ ι K) (G : Matrix ι ι K) :
    (pushGram T G).rank ≤ G.rank := by
  unfold pushGram
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem pushGram_rank (T : Matrix κ ι K) (S : Matrix ι κ K) (h : S*T=1)
    (G : Matrix ι ι K) : (pushGram T G).rank = G.rank := by
  apply le_antisymm (pushGram_rank_le T G)
  have hh := pushGram_rank_le S (pushGram T G)
  rwa [pushGram_left_inverse T S h] at hh

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem double_axis_rank (B : Matrix ι ι K)
    (T : Matrix κ (Fin 1 ⊕ (Fin 1 ⊕ ι)) K)
    (S : Matrix (Fin 1 ⊕ (Fin 1 ⊕ ι)) κ K) (hS : S*T=1) :
    (pushGram T (RationalGramAnchor.separated (RationalGramAnchor.separated B))).rank =
      B.rank + 2 := by
  rw [pushGram_rank T S hS, RationalGramAnchor.separated_rank,
    RationalGramAnchor.separated_rank]
  omega

omit [Fintype κ] in
theorem double_axis_collision_minimum
    (B : Matrix ι ι K) (hB : ∀ i, B i i = 1)
    (k : ℕ) (m : K) (hm : 0 < m) (hc : ((k+2:ℕ):K) = m^2)
    (a b : κ → K) (j : κ → Fin 1 ⊕ ι)
    (ha : ∀ v, 0 < a v) (hb : ∀ v, 0 ≤ b v ∧ b v < a v/m)
    (v₀ : κ) (hA : a v₀ = 1) (hB₀ : b v₀ = 0)
    (hf : GramFactor B k) :
    let P := rescale (fun v => 1/(m*a v))
      (pushGram (coneTable a b j)
        (RationalGramAnchor.separated (RationalGramAnchor.separated B)))
    StochasticFactor P (k+2) ∧ ∀ d, StochasticFactor P d → k+2 ≤ d := by
  obtain ⟨V, hV⟩ := (double_separated_factor_iff B k).mpr hf
  let W : Matrix (Fin 1 ⊕ (Fin 1 ⊕ ι)) (Fin (k+2)) K := V
  have hx : W (Sum.inl 0) ⬝ᵥ W (Sum.inl 0) = 1 := by
    change gram V _ _ = 1
    rw [hV]
    exact double_separated_diag B hB _
  have hu : ∀ v, W (Sum.inr (j v)) ⬝ᵥ W (Sum.inr (j v)) = 1 := by
    intro v
    change gram V _ _ = 1
    rw [hV]
    exact double_separated_diag B hB _
  have ho : ∀ v, W (Sum.inl 0) ⬝ᵥ W (Sum.inr (j v)) = 0 := by
    intro v
    change gram V _ _ = 0
    rw [hV]
    rfl
  have he : pushGram (coneTable a b j)
      (RationalGramAnchor.separated (RationalGramAnchor.separated B)) =
        gram (fun v => a v • W (Sum.inl 0) + b v • W (Sum.inr (j v))) := by
    rw [← hV, pushGram_gram (coneTable a b j) (k+2) W, coneTable_row]
  dsimp only
  rw [he]
  exact collision_factor_minimum (k+2) m hm hc _ hx a b _ ha hb hu ho v₀ hA hB₀









omit [Fintype ι] [DecidableEq ι] in
/-- Alphabet lower bound applies even to signed equal-row-sum factors,
and in particular to every nonnegative stochastic realization. -/
theorem any_alphabet_lower (G : Matrix ι ι K) (i : ι) (d k : ℕ)
    (hD : (0:K) < d) (hd : G i i = 1/(d:K))
    (V : ι → Fin k → K) (hV : gram V = G) (hs : ∀ v, ∑ j, V v j = 1) :
    d ≤ k := by
  have hn : V i ⬝ᵥ V i = 1/(d:K) := by
    change gram V i i = _
    rw [hV, hd]
  have h := alphabet_lower_bound (V i) (d:K) hD (hs i) hn
  exact_mod_cast (show (d:K) ≤ (k:K) by simpa using h)

omit [Fintype ι] [DecidableEq ι] in
theorem gram_realCast (V : ι → α → ℚ) :
    RationalGramAnchor.realCast (gram V) =
      gram (fun i j => (V i j : ℝ)) := by
  ext i j
  simp [RationalGramAnchor.realCast, gram, dotProduct]

omit [DecidableEq ι] in
theorem positiveFactor_rational_psd (G : Matrix ι ι ℚ) (d : ℕ)
    (h : PositiveFactor G d) : (RationalGramAnchor.realCast G).PosSemidef := by
  obtain ⟨V, hV, _⟩ := h
  rw [← hV, gram_realCast]
  exact gram_psd (show Matrix ι (Fin d) ℝ from fun i j => (V i j : ℝ))

omit [Fintype ι] [DecidableEq ι] in
theorem positiveFactor_real_cast (G : Matrix ι ι ℚ) (d : ℕ)
    (h : PositiveFactor G d) : PositiveFactor (RationalGramAnchor.realCast G) d := by
  obtain ⟨V, hV, hp⟩ := h
  refine ⟨fun i j => (V i j : ℝ), ?_, ?_⟩
  · rw [← hV, gram_realCast]
  · intro i j
    change (0:ℝ) < (V i j : ℝ)
    exact_mod_cast hp i j

#print axioms reflect_dot
#print axioms dot_self_nonneg
#print axioms dot_self_eq_zero
#print axioms reflect_unit_to_unit
#print axioms rotate_dot
#print axioms rotate_axis
#print axioms reflect_linear
#print axioms rotate_linear
#print axioms unit_coord
#print axioms gram_rotate
#print axioms cone_positive
#print axioms positiveAxis_unit
#print axioms positiveAxis_lower
#print axioms uniformAxis_unit
#print axioms uniformAxis_orth_sum
#print axioms gram_rowScale
#print axioms uniform_stochastic
#print axioms alphabet_lower_bound
#print axioms gram_eq_mul
#print axioms gram_rank_le
#print axioms gram_psd
#print axioms positiveFactor_rank_lower
#print axioms cone_factor
#print axioms cone_factor_minimal
#print axioms rescale_matrix
#print axioms rescale_rank
#print axioms rescale_inverse
#print axioms rescale_mask_iff
#print axioms rescale_psd_iff
#print axioms anchor_rescale_rank
#print axioms rescale_positiveFactor
#print axioms rescale_positiveFactor_iff
#print axioms collision_factor
#print axioms stochastic_minimum
#print axioms collision_anchor_diag
#print axioms collision_factor_minimum
#print axioms separated_factor_iff
#print axioms double_separated_factor_iff
#print axioms pushGram_gram
#print axioms pushGram_left_inverse
#print axioms pushGram_factor_iff
#print axioms double_axis_factor_iff
#print axioms coneTable_row
#print axioms double_separated_diag
#print axioms double_axis_positive_factor_iff
#print axioms pushGram_rank_le
#print axioms pushGram_rank
#print axioms double_axis_rank
#print axioms double_axis_collision_minimum

#print axioms any_alphabet_lower
#print axioms gram_realCast
#print axioms positiveFactor_rational_psd
#print axioms positiveFactor_real_cast

end D5.S3.QuadraticForms.PositiveCollisionGram
