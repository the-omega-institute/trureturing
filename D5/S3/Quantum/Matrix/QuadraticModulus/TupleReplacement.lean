/- GID: D5/S3/Quantum/Matrix/QuadraticModulus/TupleReplacement
   generality: G
   mirror-B: D5/B/S3/Quantum/Matrix/QuadraticModulus/TupleReplacement
   mirror-E: none(waiver:no-numerical-evidence)
   anchors: []
   utility: none
   digest: One common full Hermitian test admits actual same-modulus replacements in literal slots. -/

import D5.S3.Quantum.Matrix.QuadraticModulus.PriceComparison

/-!
# Actual simultaneous replacements for a common full test

The physical attainer is selected once in each literal slot using the same
full Hermitian tests. Every original modulus and every component trace is
preserved. The tested total may change; the exact common-test gain is the
sum of the individual nonnegative gains. This is the algebraic part of the
same-p norm argument, not a replacement for its normer/duality bridge.
-/

noncomputable section

open Matrix
open scoped ComplexConjugate

namespace D5.S3.Quantum.Matrix.QuadraticModulus

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The exact nonnegative pairing gain in one original slot. -/
def replacementGain (h : Fin 2 → ℝ) (B : Fin 2 → Matrix ι ι ℂ)
    (E : Fin 2 → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ)
    (W₀ : Matrix ι (Fin 2) ℂ) : ℝ :=
  2 * (fiberSupportValue h B W₀ (testCoupling E) - ((testCoupling E)ᴴ * W₀).trace.re)

/-- All choices are actual Hermitian reconstructions of the SAME individual
moduli, with the SAME common tests fixed first. The number of slots is
unchanged. The exact tested gain is a sum, not independently attained
marginal data. No equality of the old and new totals is asserted. -/
theorem exists_common_test_replacements
    (h : κ → Fin 2 → ℝ) (B : κ → Fin 2 → Matrix ι ι ℂ)
    (hB : ∀ i a, (B i a).IsHermitian)
    (E : Fin 2 → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ)
    (hE : ∀ a, (E a).IsHermitian)
    (W₀ : κ → Matrix ι (Fin 2) ℂ)
    (h₀ : ∀ i, blockCancellation (h i) (B i) (W₀ i) = 0) :
    ∃ W : κ → Matrix ι (Fin 2) ℂ,
      (∀ i, W i ∈ compatibleFiber (h i) (B i) (columnCovariance (W₀ i))) ∧
      (∀ i, quadraticModulus (blockOriginal (h i) (B i) (W i)) =
        quadraticModulus (blockOriginal (h i) (B i) (W₀ i))) ∧
      (∀ i a, (hermitianBlock (h i a) (B i a) (fun j => W i j a)).trace =
        (hermitianBlock (h i a) (B i a) (fun j => W₀ i j a)).trace) ∧
      (∑ i, quadraticModulus (blockOriginal (h i) (B i) (W i))) =
        ∑ i, quadraticModulus (blockOriginal (h i) (B i) (W₀ i)) ∧
      (∀ i, 0 ≤ replacementGain (h i) (B i) E (W₀ i)) ∧
      (∑ a : Fin 2, (E a *
          (∑ i, hermitianBlock (h i a) (B i a) (fun j => W i j a))).trace.re) -
        (∑ a : Fin 2, (E a *
          (∑ i, hermitianBlock (h i a) (B i a) (fun j => W₀ i j a))).trace.re) =
          ∑ i, replacementGain (h i) (B i) E (W₀ i) := by
  have hex i := exists_same_modulus_attainer (h i) (hB i)
    (W₀ i) (testCoupling E) (W₀ i) rfl (h₀ i)
  choose W hW hm he using hex
  refine ⟨W, hW, hm, ?_, ?_, ?_, ?_⟩
  · intro i a
    simp only [trace_hermitianBlock]
  · exact Finset.sum_congr rfl (fun i _ => hm i)
  · intro i
    have hb := compatible_pairing_le_support (h i) (B i) (W₀ i)
      (testCoupling E) (W₀ i) ⟨rfl, h₀ i⟩
    unfold replacementGain
    linarith
  · have hg i :
        (∑ a : Fin 2, (E a *
          hermitianBlock (h i a) (B i a) (fun j => W i j a)).trace.re) -
        (∑ a : Fin 2, (E a *
          hermitianBlock (h i a) (B i a) (fun j => W₀ i j a)).trace.re) =
            replacementGain (h i) (B i) E (W₀ i) := by
      rw [test_pairing_decomposition (h i) (B i) E hE,
        test_pairing_decomposition (h i) (B i) E hE, he i]
      unfold replacementGain
      ring
    simp only [Matrix.mul_sum, Matrix.trace_sum, map_sum]
    conv_lhs => lhs; rw [Finset.sum_comm]
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => hg i)

end D5.S3.Quantum.Matrix.QuadraticModulus
