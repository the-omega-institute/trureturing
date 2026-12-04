/- GID: D5/S3/Quantum/Matrix/QuadraticModulus/PriceComparison
   generality: G
   mirror-B: D5/B/S3/Quantum/Matrix/QuadraticModulus/PriceComparison
   mirror-E: none(waiver:no-numerical-evidence)
   anchors: []
   utility: none
   digest: The actual same-modulus attainer evaluates the full fixed-block price minimum. -/

import D5.S3.Quantum.Matrix.QuadraticModulus.FiberSupport

/-!
# The attained fixed-block price

Both the price and the full Hermitian tests are fixed before any source
factor varies. The objective is the literal original modulus trace minus
the full two-component trace pairing. The physical same-modulus attainer
is used to prove membership in the minimum-value image.
-/

noncomputable section

open Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder

namespace D5.S3.Quantum.Matrix.QuadraticModulus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def testCoupling (E : Fin 2 → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) :
    Matrix ι (Fin 2) ℂ := fun i a => E a (Sum.inr i) (Sum.inl ())

def diagonalTestPairing (h : Fin 2 → ℝ) (B : Fin 2 → Matrix ι ι ℂ)
    (E : Fin 2 → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) : ℝ :=
  ∑ a : Fin 2, ((E a (Sum.inl ()) (Sum.inl ()) * (h a : ℂ)).re +
    (((E a).toBlocks₂₂ * B a).trace).re)

/-- The full original price, with the actual quadratic input modulus. -/
def actualBlockPrice (h : Fin 2 → ℝ) (B : Fin 2 → Matrix ι ι ℂ)
    (D : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ)
    (E : Fin 2 → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ)
    (W : Matrix ι (Fin 2) ℂ) : ℝ :=
  (D * quadraticModulus (blockOriginal h B W)).trace.re -
    ∑ a : Fin 2, (E a * hermitianBlock (h a) (B a) (fun i => W i a)).trace.re

private theorem trace_test_block (h : ℝ) (B : Matrix ι ι ℂ)
    (E : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) (w : ι → ℂ) :
    (E * hermitianBlock h B w).trace = E (Sum.inl ()) (Sum.inl ()) * (h : ℂ) +
      (E.toBlocks₂₂ * B).trace +
        ∑ i : ι, (E (Sum.inl ()) (Sum.inr i) * w i +
          E (Sum.inr i) (Sum.inl ()) * star (w i)) := by
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_sum_type,
    hermitianBlock, Matrix.toBlocks₂₂, Matrix.of_apply, Finset.sum_add_distrib]
  ring

private theorem test_pairing_decomposition (h : Fin 2 → ℝ)
    (B : Fin 2 → Matrix ι ι ℂ)
    (E : Fin 2 → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ)
    (hE : ∀ a, (E a).IsHermitian) (W : Matrix ι (Fin 2) ℂ) :
    (∑ a : Fin 2, (E a * hermitianBlock (h a) (B a) (fun i => W i a)).trace.re) =
      diagonalTestPairing h B E + 2 * ((testCoupling E)ᴴ * W).trace.re := by
  have hc (a : Fin 2) (i : ι) :
      (E a (Sum.inl ()) (Sum.inr i) * W i a +
        E a (Sum.inr i) (Sum.inl ()) * star (W i a)).re =
      2 * (star (testCoupling E i a) * W i a).re := by
    rw [← (hE a).apply (Sum.inl ()) (Sum.inr i)]
    simp [testCoupling, Complex.mul_re, Complex.mul_im]
    ring
  simp only [trace_test_block, map_add, map_sum, hc, diagonalTestPairing,
    Finset.sum_add_distrib, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]

/-- The explicit radical value, rather than a definition by optimization. -/
def fixedBlockPriceValue (h : Fin 2 → ℝ) (B : Fin 2 → Matrix ι ι ℂ)
    (D : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ)
    (E : Fin 2 → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ)
    (F W₀ : Matrix ι (Fin 2) ℂ) : ℝ :=
  (D * quadraticModulus (blockOriginal h B W₀)).trace.re -
    diagonalTestPairing h B E - 2 * fiberSupportValue h B F (testCoupling E)

/-- The minimum is attained by an actual SAME-modulus Hermitian
reconstruction. The price and tests are the SAME for the whole fiber. -/
theorem attained_fixed_block_price (h : Fin 2 → ℝ)
    {B : Fin 2 → Matrix ι ι ℂ} (hB : ∀ a, (B a).IsHermitian)
    (D : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ)
    (E : Fin 2 → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ)
    (hE : ∀ a, (E a).IsHermitian) (F W₀ : Matrix ι (Fin 2) ℂ)
    (hC : columnCovariance W₀ = columnCovariance F)
    (h₀ : blockCancellation h B W₀ = 0) :
    IsLeast (actualBlockPrice h B D E '' compatibleFiber h B (columnCovariance F))
      (fixedBlockPriceValue h B D E F W₀) := by
  constructor
  · obtain ⟨W, hW, hm, he⟩ := exists_same_modulus_attainer h hB F (testCoupling E) W₀ hC h₀
    refine ⟨W, hW, ?_⟩
    unfold actualBlockPrice fixedBlockPriceValue
    rw [hm, test_pairing_decomposition h B E hE, he]
    ring
  · rintro y ⟨W, hW, rfl⟩
    have hb := compatible_pairing_le_support h B F (testCoupling E) W hW
    have hm := compatibleFiber_modulus h hB h₀ (W := W)
      (by simpa only [hC] using hW)
    unfold actualBlockPrice fixedBlockPriceValue
    rw [hm, test_pairing_decomposition h B E hE]
    linarith

end D5.S3.Quantum.Matrix.QuadraticModulus
