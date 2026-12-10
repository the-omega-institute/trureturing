/- GID: D5/S3/Quantum/Entanglement/AbsolutePPT/RealProductFlatTranspose
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/AbsolutePPT/RealProductFlatTranspose
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Partial transpose of a symmetric Gram with flat real product readouts. -/

import D5.S3.Quantum.Foundation.FlatRealCompositionGram
import D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite (partialTranspose)

namespace D5.S3.Quantum.Entanglement.AbsolutePPT.RealProductFlatTranspose

variable {m n : Type*}

private theorem product_add_left (u x : m → ℝ) (v : n → ℝ) :
    productVector (u + x) v = productVector u v + productVector x v := by
  funext p
  simp [productVector, add_mul]

private theorem product_add_right (u : m → ℝ) (v y : n → ℝ) :
    productVector u (v + y) = productVector u v + productVector u y := by
  funext p
  simp [productVector, mul_add]

private theorem product_basis [DecidableEq m] [DecidableEq n] (i : m) (j : n) :
    productVector (Pi.single i 1) (Pi.single j 1) = Pi.single (i, j) 1 := by
  funext ⟨k, l⟩
  by_cases hi : i = k <;> by_cases hj : j = l <;>
    simp [productVector, Prod.mk.injEq, hi, hj]

variable [Fintype m] [Fintype n]

private theorem product_dot_self (u : m → ℝ) (v : n → ℝ) :
    productVector u v ⬝ᵥ productVector u v = (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  simp only [dotProduct, productVector, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The second-factor index swap negates every real symmetric matrix invisible
to all real product-vector quadratic readings. -/
private theorem product_readout_kernel_second_swap (A : Matrix (m × n) (m × n) ℝ)
    (hA : Aᵀ = A) (hzero : ∀ u v, productVector u v ⬝ᵥ (A *ᵥ productVector u v) = 0)
    (i k : m) (j l : n) : A (i, l) (k, j) = -A (i, j) (k, l) := by
  have symmetric (p q : m × n → ℝ) : p ⬝ᵥ (A *ᵥ q) = q ⬝ᵥ (A *ᵥ p) := by
    rw [← Matrix.dotProduct_transpose_mulVec A p q, hA]
  have first (u x : m → ℝ) (v : n → ℝ) :
      productVector u v ⬝ᵥ (A *ᵥ productVector x v) = 0 := by
    have h := hzero (u + x) v
    simp only [product_add_left, Matrix.mulVec_add, add_dotProduct, dotProduct_add] at h
    linarith only [h, hzero u v, hzero x v, symmetric (productVector u v) (productVector x v)]
  have second (u x : m → ℝ) (v y : n → ℝ) :
      productVector u y ⬝ᵥ (A *ᵥ productVector x v) =
        -(productVector u v ⬝ᵥ (A *ᵥ productVector x y)) := by
    have h := first u x (v + y)
    simp only [product_add_right, Matrix.mulVec_add, add_dotProduct, dotProduct_add] at h
    linarith only [h, first u x v, first u x y]
  classical
  simpa only [product_basis, Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply] using
    second (Pi.single i 1) (Pi.single k 1) (Pi.single j 1) (Pi.single l 1)

/-- The partial transpose of a real product-flat raw Gram has entries of
twice the identity minus the original Gram. -/
private theorem flat_gram_partial_transpose [DecidableEq m] [DecidableEq n] (C : Matrix (m × n) (m × n) ℝ) (hC : Cᵀ = C)
    (hflat : ∀ u v, productVector u v ⬝ᵥ (C *ᵥ productVector u v) =
      (u ⬝ᵥ u) * (v ⬝ᵥ v)) :
    (fun (p q : m × n) => C (p.1, q.2) (q.1, p.2)) = ((2 : ℝ) • 1 - C : Matrix (m × n) (m × n) ℝ) := by
  classical
  have hzero (u : m → ℝ) (v : n → ℝ) :
      productVector u v ⬝ᵥ ((C - 1) *ᵥ productVector u v) = 0 := by
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hflat,
      product_dot_self, sub_self]
  funext ⟨i,j⟩ ⟨k,l⟩
  have h := product_readout_kernel_second_swap (C - 1)
    (by rw [Matrix.transpose_sub, Matrix.transpose_one, hC]) hzero i k j l
  have same : (1 : Matrix (m × n) (m × n) ℝ) (i,l) (k,j) =
      (1 : Matrix (m × n) (m × n) ℝ) (i,j) (k,l) := by
    by_cases hj : j = l
    · subst l
      rfl
    · have hlj : l ≠ j := Ne.symm hj
      simp [Prod.mk.injEq, hj, hlj]
  rw [Matrix.sub_apply, Matrix.sub_apply, same] at h
  change _ = 2 * (1 : Matrix (m × n) (m × n) ℝ) (i,j) (k,l) - C (i,j) (k,l)
  linarith only [h]

/-- With the repository's partial transpose on the complexified input, the raw
product-flat Gram is sent to twice the identity minus the raw Gram. -/
theorem partialTranspose_ofReal_flat_gram [DecidableEq m] [DecidableEq n]
    (C : Matrix (m × n) (m × n) ℝ) (hC : Cᵀ = C)
    (hflat : ∀ u v, productVector u v ⬝ᵥ (C *ᵥ productVector u v) =
      (u ⬝ᵥ u) * (v ⬝ᵥ v)) :
    partialTranspose (C.map Complex.ofReal) =
      (2 : ℂ) • (1 : Matrix (m × n) (m × n) ℂ) - C.map Complex.ofReal := by
  ext a b
  have h := congrFun (congrFun (flat_gram_partial_transpose C hC hflat) a) b
  change C (a.1, b.2) (b.1, a.2) = 2 * (1 : Matrix (m × n) (m × n) ℝ) a b - C a b at h
  change (↑(C (a.1, b.2) (b.1, a.2)) : ℂ) =
    2 * (1 : Matrix (m × n) (m × n) ℂ) a b - (↑(C a b) : ℂ)
  rw [h, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
  by_cases hab : a = b <;> simp [Matrix.one_apply, hab]


end D5.S3.Quantum.Entanglement.AbsolutePPT.RealProductFlatTranspose
