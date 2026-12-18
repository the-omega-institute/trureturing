/- GID: D5/S3/Quantum/AURICOmega/Products/TwoCellReadingFeatureRank
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/TwoCellReadingFeatureRank
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two-cell quaternion readings: Gram criterion |eps| <= 1, feature dimensions 8, 25, 17. -/

import D5.S3.Quantum.AURICOmega.Products.TwoCellReading
import D5.S3.Quantum.AURICOmega.Products.TensorReadingFeatureRank

/-! Positive semidefiniteness and feature dimensions of two-cell quaternion readings.

With `a = (1 + ε) / 4` and `b = (1 - ε) / 4`, the joint reading of two unit-quaternion cells is
`a + b (n₁ + n₂) + a n₁ n₂`, where `nₐ = ⟪xₐ, yₐ⟫`. For `-1 ≤ ε ≤ 1` both coefficients are
nonnegative and the reading is the Gram kernel of
`x ↦ (√a, √b x₁, √b x₂, √a x₁ ⊗ x₂)` in Euclidean `1 + 4 + 4 + 16 = 25`-space, so all finite Gram
forms are nonnegative. For `ε > 1` the four configurations `(s₁, s₂)` with `s₁, s₂ = ±1`, weighted
by the sign `s₁`, give a negative Gram form, and for `ε < -1` the same configurations with equal
weights do.

On `-1 ≤ ε ≤ 1` the least real feature dimension is classified. At `ε = -1` the reading is
`(n₁ + n₂) / 2` and the dimension is `8`: the eight configurations `(e, 1)`, `(1, e)` for
`e ∈ {i, j, k}`, `(1, 1)` and `(-1, 1)` have linearly independent feature vectors. For
`-1 < ε < 1` all coefficients are positive and the dimension is `25`: the `5 × 5` grid of
configurations over `-1, 1, i, j, k` in each cell has linearly independent feature vectors. At
`ε = 1` the reading is `(1 + n₁ n₂) / 2`, the tensor reading of two cells, and the dimension
`1 + 4 ^ 2 = 17` is transported from `TensorReadingFeatureRank`. -/

open scoped InnerProductSpace Quaternion

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Products.TwoCellReadingFeatureRank

open D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open D5.S3.Quantum.AURICOmega.QuaternionModelMaximality (basis4 inner_basis4)
open D5.S3.Quantum.AURICOmega.Products.TwoCellReading
open D5.S3.Quantum.AURICOmega.Products.TensorReadingFeatureRank
  (tensorReading tensorReading_least_feature_rank)
open Quaternion (equivTuple equivTuple_apply)

/-- A kernel that is a nonnegatively weighted sum of products of coordinates over a finite index
type of cardinality `r` is the Gram kernel of a map into Euclidean `r`-space. -/
private theorem exists_feature_of_weighted_sum {X ι : Type*} [Fintype ι] {r : ℕ}
    (h : Fintype.card ι = r) (K : X → X → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (g : X → ι → ℝ) (hK : ∀ x y, K x y = ∑ i, w i * (g x i * g y i)) :
    ∃ φ : X → EuclideanSpace ℝ (Fin r), ∀ x y, K x y = ⟪φ x, φ y⟫_ℝ := by
  let e : ι ≃ Fin r := Fintype.equivFinOfCardEq h
  refine ⟨fun x => WithLp.toLp 2 fun k => Real.sqrt (w (e.symm k)) * g x (e.symm k),
    fun x y => ?_⟩
  rw [hK, EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, star_trivial]
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs := Real.mul_self_sqrt (hw (e.symm k))
  linear_combination -(g x (e.symm k) * g y (e.symm k)) * hs

/-- If the readings of the sample points `p` admit only the trivial vanishing combination of
rows, the feature vectors of `p` are linearly independent, so the dimension is at least the
number of samples. -/
private theorem card_le_of_gram {X ι : Type*} [Fintype ι] {K : X → X → ℝ} {r : ℕ}
    {φ : X → EuclideanSpace ℝ (Fin r)} (hφ : ∀ x y, K x y = ⟪φ x, φ y⟫_ℝ) (p : ι → X)
    (h : ∀ g : ι → ℝ, (∀ j, ∑ i, g i * K (p i) (p j) = 0) → ∀ i, g i = 0) :
    Fintype.card ι ≤ r := by
  have hli : LinearIndependent ℝ (φ ∘ p) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    refine h g fun j => ?_
    have hj := congrArg (fun v => ⟪v, φ (p j)⟫_ℝ) hg
    simpa [sum_inner, real_inner_smul_left, hφ] using hj
  simpa using hli.fintype_card_le_finrank

/-- The coordinates `(1, re q, imI q, imJ q, imK q)` of a quaternion. -/
private def coord (q : ℍ[ℝ]) : Fin 5 → ℝ := Matrix.vecCons 1 (equivTuple ℝ q)

/-- The weight `(1 + ε) / 4` on the constant and the product block, `(1 - ε) / 4` on the two
linear blocks. -/
private def wt (ε : ℝ) (k l : Fin 5) : ℝ :=
  if k = 0 then (if l = 0 then (1 + ε) / 4 else (1 - ε) / 4)
  else (if l = 0 then (1 - ε) / 4 else (1 + ε) / 4)

/-- The joint reading as a weighted sum of products of coordinates. -/
private theorem reading_eq_sum (ε : ℝ) (x y : unitary ℍ[ℝ] × unitary ℍ[ℝ]) :
    reading ε x y = ∑ k, ∑ l, wt ε k l *
      ((coord x.1 k * coord y.1 k) * (coord x.2 l * coord y.2 l)) := by
  rw [reading_eq_inner, inner_eq_components, inner_eq_components]
  simp only [wt, Fin.isValue, coord, equivTuple_apply, ite_mul, Finset.sum_ite_irrel,
    Fin.sum_univ_five, ↓reduceIte, Matrix.cons_val_zero, mul_one, one_ne_zero,
    Matrix.cons_val_one, Fin.reduceEq, Matrix.cons_val, one_mul]
  ring

/-- For `-1 ≤ ε ≤ 1` the joint reading is the Gram kernel of a map into Euclidean
`25`-space. -/
theorem exists_feature_twentyFive {ε : ℝ} (hε₁ : -1 ≤ ε) (hε₂ : ε ≤ 1) :
    ∃ φ : unitary ℍ[ℝ] × unitary ℍ[ℝ] → EuclideanSpace ℝ (Fin 25),
      ∀ x y, reading ε x y = ⟪φ x, φ y⟫_ℝ := by
  refine exists_feature_of_weighted_sum (ι := Fin 5 × Fin 5) (by simp) (reading ε)
    (fun kl => wt ε kl.1 kl.2) (fun kl => by unfold wt; split_ifs <;> linarith)
    (fun x kl => coord x.1 kl.1 * coord x.2 kl.2) fun x y => ?_
  rw [reading_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The four configurations `(±1, ±1)`. -/
private def signPts : Fin 4 → unitary ℍ[ℝ] × unitary ℍ[ℝ] :=
  ![(1, 1), (1, -1), (-1, 1), (-1, -1)]

/-- Every finite Gram form of the joint reading is nonnegative exactly when `-1 ≤ ε ≤ 1`. -/
theorem gram_nonneg_iff (ε : ℝ) :
    (∀ (n : ℕ) (x : Fin n → unitary ℍ[ℝ] × unitary ℍ[ℝ]) (c : Fin n → ℝ),
      0 ≤ ∑ i, ∑ j, c i * c j * reading ε (x i) (x j)) ↔ -1 ≤ ε ∧ ε ≤ 1 := by
  constructor
  · intro h
    have h₁ := h 4 signPts ![1, 1, 1, 1]
    have h₂ := h 4 signPts ![1, 1, -1, -1]
    simp only [signPts, reading_eq_inner, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
      mul_one, OneMemClass.coe_one, Matrix.cons_val_one, Unitary.coe_neg, inner_neg_right, mul_neg,
      Matrix.cons_val, neg_mul, neg_neg, inner_self_eq_norm_sq_to_K, norm_one,
      RCLike.ofReal_real_eq_id, id_eq, one_pow, one_mul, add_neg_cancel, mul_zero, add_zero,
      neg_add_cancel, inner_neg_left, zero_add, neg_zero, neg_add_rev,
      add_add_neg_add_cancel] at h₁ h₂
    norm_num at h₁ h₂
    constructor <;> linarith
  · rintro ⟨hε₁, hε₂⟩ n x c
    obtain ⟨φ, hφ⟩ := exists_feature_twentyFive hε₁ hε₂
    have h := real_inner_self_nonneg (x := ∑ i, c i • φ (x i))
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, ← hφ] at h
    refine h.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    rw [hφ (x j) (x i), hφ (x i) (x j), real_inner_comm]
    ring

/-- The eight configurations `(e, 1)` for `e ∈ {i, j, k}`, `(1, e)` for `e ∈ {i, j, k}`,
`(1, 1)` and `(-1, 1)`. -/
private def negOnePts : Fin 8 → unitary ℍ[ℝ] × unitary ℍ[ℝ] :=
  ![(basis4 1, basis4 0), (basis4 2, basis4 0), (basis4 3, basis4 0),
    (basis4 0, basis4 1), (basis4 0, basis4 2), (basis4 0, basis4 3),
    (basis4 0, basis4 0), (-basis4 0, basis4 0)]

/-- The feature map `x ↦ (1 / √2) (x₁, x₂)` at `ε = -1`. -/
private theorem exists_feature_eight :
    ∃ φ : unitary ℍ[ℝ] × unitary ℍ[ℝ] → EuclideanSpace ℝ (Fin 8),
      ∀ x y, reading (-1) x y = ⟪φ x, φ y⟫_ℝ := by
  refine exists_feature_of_weighted_sum (ι := Fin 4 ⊕ Fin 4) (by simp) (reading (-1))
    (fun _ => 1 / 2) (fun _ => by norm_num)
    (fun x => Sum.elim (equivTuple ℝ (x.1 : ℍ[ℝ])) (equivTuple ℝ (x.2 : ℍ[ℝ]))) ?_
  intro x y
  rw [reading_eq_inner, inner_eq_components, inner_eq_components]
  simp only [add_neg_cancel, zero_div, sub_neg_eq_add, zero_add, zero_mul, add_zero, one_div,
    equivTuple_apply, Fintype.sum_sum_type, Sum.elim_inl, Fin.sum_univ_four, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Sum.elim_inr]
  ring

/-- For `ε = -1` the least dimension of a real Euclidean space carrying a feature map of the joint
reading `(n₁ + n₂) / 2` is `8`. -/
private theorem least_feature_rank_neg_one :
    IsLeast {r : ℕ | ∃ φ : unitary ℍ[ℝ] × unitary ℍ[ℝ] → EuclideanSpace ℝ (Fin r),
      ∀ x y, reading (-1) x y = ⟪φ x, φ y⟫_ℝ} 8 := by
  refine ⟨exists_feature_eight, fun r ⟨φ, hφ⟩ => ?_⟩
  have h8 := card_le_of_gram hφ negOnePts fun g hg => by
    have e : ∀ j, ∑ i, g i * reading (-1) (negOnePts i) (negOnePts j) = 0 := hg
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    have e3 := e 3
    have e4 := e 4
    have e5 := e 5
    have e6 := e 6
    have e7 := e 7
    simp only [negOnePts, Fin.isValue, Matrix.cons_val_zero, reading_eq_inner, add_neg_cancel,
      zero_div, sub_neg_eq_add, zero_add, zero_mul, add_zero, Fin.sum_univ_eight,
      inner_self_eq_norm_sq_to_K, CStarRing.norm_coe_unitary, RCLike.ofReal_real_eq_id, id_eq,
      one_pow, Matrix.cons_val_one, inner_basis4, Fin.reduceEq, ↓reduceIte, mul_one,
      Matrix.cons_val, zero_ne_one, one_ne_zero, mul_zero, Unitary.coe_neg, inner_neg_left,
      neg_zero, mul_neg, neg_add_cancel, inner_neg_right, neg_mul, neg_neg]
      at e0 e1 e2 e3 e4 e5 e6 e7
    norm_num at e0 e1 e2 e3 e4 e5 e6 e7
    intro i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      linarith
  simpa using h8

/-- The weights are positive strictly inside the admissible range. -/
private theorem wt_pos {ε : ℝ} (hε : |ε| < 1) (k l : Fin 5) : 0 < wt ε k l := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hε
  unfold wt
  split_ifs <;> linarith

/-- The weighted coordinate feature map into Euclidean `Fin 5 × Fin 5`-space. -/
private def wfeature (ε : ℝ) (x : unitary ℍ[ℝ] × unitary ℍ[ℝ]) :
    EuclideanSpace ℝ (Fin 5 × Fin 5) :=
  WithLp.toLp 2 fun kl => Real.sqrt (wt ε kl.1 kl.2) * (coord x.1 kl.1 * coord x.2 kl.2)

/-- For `|ε| < 1` the weighted coordinate feature map is a feature map of the joint reading. -/
private theorem inner_wfeature {ε : ℝ} (hε : |ε| < 1) (x y : unitary ℍ[ℝ] × unitary ℍ[ℝ]) :
    ⟪wfeature ε x, wfeature ε y⟫_ℝ = reading ε x y := by
  rw [reading_eq_sum, wfeature, wfeature, EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, star_trivial, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have hw := Real.mul_self_sqrt (wt_pos hε k l).le
  linear_combination
    (coord x.1 k * coord y.1 k * (coord x.2 l * coord y.2 l)) * hw

/-- The five sample quaternions `-1, 1, i, j, k`. -/
private def points : Fin 5 → unitary ℍ[ℝ] := Matrix.vecCons (-1) basis4

/-- The matrix whose rows are the coordinates of `-1, 1, i, j, k`. -/
private def P : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i k => coord (points i : ℍ[ℝ]) k

/-- The coordinate matrix of the five sample quaternions is invertible. -/
private theorem P_isUnit : IsUnit P := by
  have h : P = !![1, -1, 0, 0, 0; 1, 1, 0, 0, 0; 1, 0, 1, 0, 0; 1, 0, 0, 1, 0;
      1, 0, 0, 0, 1] := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      norm_num [P, coord, equivTuple_apply, points, basis4, unitI, unitJ, Unitary.coe_neg,
        OneMemClass.coe_one, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul]
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, h]
  norm_num [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.det_unique,
    Matrix.submatrix_apply, Fin.succAbove]

/-- For `|ε| < 1` any feature map of the joint reading sends the `25` grid configurations over
`-1, 1, i, j, k` to linearly independent vectors. -/
private theorem twentyFive_le {ε : ℝ} (hε : |ε| < 1) {r : ℕ}
    {φ : unitary ℍ[ℝ] × unitary ℍ[ℝ] → EuclideanSpace ℝ (Fin r)}
    (hφ : ∀ x y, reading ε x y = ⟪φ x, φ y⟫_ℝ) : 25 ≤ r := by
  classical
  let s : Fin 5 × Fin 5 → unitary ℍ[ℝ] × unitary ℍ[ℝ] := fun z => (points z.1, points z.2)
  have hcard : Fintype.card (Fin 5 × Fin 5) = 25 := by simp
  rw [← hcard]
  refine card_le_of_gram hφ s fun c hc => ?_
  -- The same combination of the weighted coordinate features vanishes.
  have hψ : ∑ z, c z • wfeature ε (s z) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      inner_wfeature hε]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← mul_zero (c j), ← hc j, Finset.mul_sum]
  -- Hence every weighted coordinate of the combination vanishes.
  have hS : ∀ k l, ∑ z : Fin 5 × Fin 5,
      c z * (coord (points z.1 : ℍ[ℝ]) k * coord (points z.2 : ℍ[ℝ]) l) = 0 := by
    intro k l
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 5 × Fin 5) => v.ofLp (k, l)) hψ
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, wfeature, WithLp.ofLp_zero, Pi.zero_apply, s] at h
    have hw := Real.sqrt_pos.mpr (wt_pos hε k l)
    have h' : Real.sqrt (wt ε k l) * ∑ z : Fin 5 × Fin 5,
        c z * (coord (points z.1 : ℍ[ℝ]) k * coord (points z.2 : ℍ[ℝ]) l) = 0 := by
      rw [Finset.mul_sum]
      exact Eq.trans (Finset.sum_congr rfl fun z _ => by ring) h
    exact (mul_eq_zero.mp h').resolve_left hw.ne'
  -- In matrix form `Pᵀ C P = 0` with `P` invertible, so `C = 0`.
  let C : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j => c (i, j)
  have hM : P.transpose * C * P = P.transpose * 0 * P := by
    rw [Matrix.mul_zero, Matrix.zero_mul]
    ext k l
    refine Eq.trans ?_ ((hS k l).trans (Matrix.zero_apply k l).symm)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, P, C, Matrix.of_apply,
      Finset.sum_mul, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hC : C = 0 :=
    (Matrix.isUnit_transpose P).mpr P_isUnit |>.mul_left_cancel (P_isUnit.mul_right_cancel hM)
  intro z
  simpa [C] using congrFun (congrFun hC z.1) z.2

/-- For `|ε| < 1` the least dimension of a real Euclidean space carrying a feature map of the
joint reading is `25`. -/
private theorem least_feature_rank_of_abs_lt_one {ε : ℝ} (hε : |ε| < 1) :
    IsLeast {r : ℕ | ∃ φ : unitary ℍ[ℝ] × unitary ℍ[ℝ] → EuclideanSpace ℝ (Fin r),
      ∀ x y, reading ε x y = ⟪φ x, φ y⟫_ℝ} 25 := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hε
  exact ⟨exists_feature_twentyFive h₁.le h₂.le, fun r ⟨φ, hφ⟩ => twentyFive_le hε hφ⟩

/-- The tensor reading of two cells is the joint reading at `ε = 1`. -/
private theorem tensorReading_two (x y : Fin 2 → unitary ℍ[ℝ]) :
    tensorReading 2 x y = reading 1 (x 0, x 1) (y 0, y 1) := by
  rw [reading_eq_inner, tensorReading, Fin.prod_univ_two]
  ring

/-- For `ε = 1` the least dimension of a real Euclidean space carrying a feature map of the joint
reading `(1 + n₁ n₂) / 2` is `17`, the case of two cells of the tensor reading. -/
private theorem least_feature_rank_one :
    IsLeast {r : ℕ | ∃ φ : unitary ℍ[ℝ] × unitary ℍ[ℝ] → EuclideanSpace ℝ (Fin r),
      ∀ x y, reading 1 x y = ⟪φ x, φ y⟫_ℝ} 17 := by
  have hset : {r : ℕ | ∃ φ : unitary ℍ[ℝ] × unitary ℍ[ℝ] → EuclideanSpace ℝ (Fin r),
        ∀ x y, reading 1 x y = ⟪φ x, φ y⟫_ℝ} =
      {r : ℕ | ∃ φ : (Fin 2 → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin r),
        ∀ x y, tensorReading 2 x y = ⟪φ x, φ y⟫_ℝ} := by
    ext r
    constructor
    · rintro ⟨φ, hφ⟩
      exact ⟨fun x => φ (x 0, x 1), fun x y => by rw [tensorReading_two, hφ]⟩
    · rintro ⟨ψ, hψ⟩
      refine ⟨fun p => ψ ![p.1, p.2], fun x y => ?_⟩
      rw [← hψ, tensorReading_two]
      rfl
  rw [hset]
  exact tensorReading_least_feature_rank (N := 2) (by norm_num)

/-- The least dimension of a real Euclidean space carrying a feature map of the joint reading with
parameter `ε`, for `-1 ≤ ε ≤ 1`: it is `8` at `ε = -1`, `17` at `ε = 1` and `25` in between. -/
theorem least_feature_rank {ε : ℝ} (hε₁ : -1 ≤ ε) (hε₂ : ε ≤ 1) :
    IsLeast {r : ℕ | ∃ φ : unitary ℍ[ℝ] × unitary ℍ[ℝ] → EuclideanSpace ℝ (Fin r),
      ∀ x y, reading ε x y = ⟪φ x, φ y⟫_ℝ}
      (if ε = -1 then 8 else if ε = 1 then 17 else 25) := by
  split_ifs with h₁ h₂
  · subst h₁
    exact least_feature_rank_neg_one
  · subst h₂
    exact least_feature_rank_one
  · exact least_feature_rank_of_abs_lt_one
      (abs_lt.mpr ⟨lt_of_le_of_ne hε₁ (Ne.symm h₁), lt_of_le_of_ne hε₂ h₂⟩)

end D5.S3.Quantum.AURICOmega.Products.TwoCellReadingFeatureRank
