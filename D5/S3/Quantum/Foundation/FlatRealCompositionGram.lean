import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix

open scoped MatrixOrder

namespace D5.S3.Quantum.Foundation.FlatRealCompositionGram

/-- A product vector in the computational coordinates of a real tensor product. -/
def productVector {m n : Type*} (u : m → ℝ) (v : n → ℝ) : m × n → ℝ :=
  fun ij => u ij.1 * v ij.2

private theorem gram_quadratic {ι r : Type*} [Fintype ι] [Fintype r]
    (G : Matrix r ι ℝ) (w : ι → ℝ) :
    w ⬝ᵥ ((Gᵀ * G) *ᵥ w) = (G *ᵥ w) ⬝ᵥ (G *ᵥ w) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]

/-- Full flatness of the unnormalized Gram matrix is equivalent to the squared
norm identity for the bilinear map obtained from its columns. -/
private theorem gram_product_flat_iff {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (G : Matrix r (m × n) ℝ) :
    (∀ (u : m → ℝ) (v : n → ℝ),
      productVector u v ⬝ᵥ ((Gᵀ * G) *ᵥ productVector u v) = (u ⬝ᵥ u) * (v ⬝ᵥ v)) ↔
    (∀ (u : m → ℝ) (v : n → ℝ),
      (G *ᵥ productVector u v) ⬝ᵥ (G *ᵥ productVector u v) = (u ⬝ᵥ u) * (v ⬝ᵥ v)) := by
  simp only [gram_quadratic]

private theorem gram_trace {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (G : Matrix r (m × n) ℝ)
    (h : ∀ (u : m → ℝ) (v : n → ℝ),
      productVector u v ⬝ᵥ ((Gᵀ * G) *ᵥ productVector u v) = (u ⬝ᵥ u) * (v ⬝ᵥ v)) :
    (Gᵀ * G).trace = (Fintype.card (m × n) : ℝ) := by
  classical
  have hdiag (ij : m × n) : (Gᵀ * G) ij ij = 1 := by
    have hp : productVector (Pi.single ij.1 1) (Pi.single ij.2 1) = Pi.single ij 1 := by
      rcases ij with ⟨i, j⟩
      funext ⟨k, l⟩
      by_cases h₁ : i = k <;> by_cases h₂ : j = l <;>
        simp [productVector, Prod.mk.injEq, h₁, h₂]
    simpa [hp, Matrix.mulVec_single_one, Matrix.col_apply] using
      h (Pi.single ij.1 1) (Pi.single ij.2 1)
  simp [Matrix.trace, Matrix.diag_apply, hdiag]

/-- For nonempty factors, a rectangular coefficient matrix has the product norm identity
exactly when its normalized Gram matrix is a flat density of the same rank. -/
theorem normalized_gram_density_iff {m n r : Type*}
    [Fintype m] [Fintype n] [Fintype r] [Nonempty m] [Nonempty n]
    (G : Matrix r (m × n) ℝ) :
    let d := (Fintype.card (m × n) : ℝ)
    let B := d⁻¹ • (Gᵀ * G)
    (B.PosSemidef ∧ B.trace = 1 ∧ B.rank = G.rank ∧
      ∀ (u : m → ℝ) (v : n → ℝ),
        productVector u v ⬝ᵥ (B *ᵥ productVector u v) = d⁻¹ * ((u ⬝ᵥ u) * (v ⬝ᵥ v))) ↔
    (∀ (u : m → ℝ) (v : n → ℝ),
      (G *ᵥ productVector u v) ⬝ᵥ (G *ᵥ productVector u v) = (u ⬝ᵥ u) * (v ⬝ᵥ v)) := by
  dsimp only
  let d := (Fintype.card (m × n) : ℝ)
  have hd : 0 < d := by positivity
  have hd' : d⁻¹ ≠ 0 := inv_ne_zero hd.ne'
  constructor
  · rintro ⟨_, _, _, h⟩
    intro u v
    have he := h u v
    change productVector u v ⬝ᵥ ((d⁻¹ • (Gᵀ * G)) *ᵥ productVector u v) = _ at he
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, gram_quadratic] at he
    exact mul_left_cancel₀ hd' he
  · intro h
    have hflat := (gram_product_flat_iff G).mpr h
    have hpos : (Gᵀ * G).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self G
    refine ⟨hpos.smul (inv_nonneg.mpr hd.le), ?_, ?_, ?_⟩
    · rw [Matrix.trace_smul, smul_eq_mul, gram_trace G hflat]
      exact inv_mul_cancel₀ hd.ne'
    · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hd'),
        Matrix.rank_transpose_mul_self]
    · intro u v
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hflat]

/-- Every flat PSD input has a square Gram coefficient matrix with the product norm
identity. The coefficient matrix has the same rank as the input density. -/
theorem exists_square_gram_of_flat {m n : Type*}
    [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    (B : Matrix (m × n) (m × n) ℝ) (hB : B.PosSemidef)
    (hflat : ∀ (u : m → ℝ) (v : n → ℝ),
      productVector u v ⬝ᵥ (B *ᵥ productVector u v) =
        (Fintype.card (m × n) : ℝ)⁻¹ * ((u ⬝ᵥ u) * (v ⬝ᵥ v))) :
    ∃ G : Matrix (m × n) (m × n) ℝ,
      (Fintype.card (m × n) : ℝ) • B = Gᵀ * G ∧ G.rank = B.rank ∧
      ∀ (u : m → ℝ) (v : n → ℝ),
        (G *ᵥ productVector u v) ⬝ᵥ (G *ᵥ productVector u v) = (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  classical
  let d := (Fintype.card (m × n) : ℝ)
  have hd : 0 < d := by positivity
  have hScaled : (d • B).PosSemidef := hB.smul hd.le
  obtain ⟨G, hG⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hScaled.nonneg
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hG
  refine ⟨G, hG, ?_, (gram_product_flat_iff G).mp ?_⟩
  · rw [← Matrix.rank_transpose_mul_self G, ← hG]
    exact Matrix.rank_smul_of_mem_nonZeroDivisors B (mem_nonZeroDivisors_of_ne_zero hd.ne')
  · intro u v
    rw [← hG, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hflat, ← mul_assoc,
      mul_inv_cancel₀ hd.ne', one_mul]

end D5.S3.Quantum.Foundation.FlatRealCompositionGram
