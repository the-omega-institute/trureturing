/- GID: D5/S3/Quantum/AURICOmega/UnitFidelityReadingRows
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/UnitFidelityReadingRows
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Unit mutual fidelity is equivalent to equality of all rational kernel readings. -/

import OmegaBuild.Commands
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef

compile_only_with_mathlib

namespace D5.S3.Quantum.AURICOmega.UnitFidelityReadingRows

/-- For a normalized symmetric rational PSD kernel, unit mutual fidelity is equivalent
    to equality of the complete reading rows. -/
theorem unit_fidelity_iff_reading_eq {M : Type*} (k : M → M → ℚ)
    (hsymm : ∀ a b, k a b = k b a) (hdiag : ∀ a, k a a = 1)
    (hgram : ∀ (n : ℕ) (s : Fin n → M) (c : Fin n → ℚ),
      0 ≤ ∑ i, ∑ j, c i * c j * k (s i) (s j)) (x y : M) :
    k x y = 1 ↔ ∀ z, k x z = k y z := by
  constructor
  · intro hxy z
    let s : Fin 3 → M := ![x, y, z]
    let A : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun i j => k (s i) (s j)
    have hA : A.PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨
      by ext i j; exact hsymm (s j) (s i),
      fun c => by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
        convert hgram 3 s c using 3 with i j
        simp only [A, Matrix.of_apply]
        ring⟩
    let d : Fin 3 → ℚ := ![1, -1, 0]
    have hyx : k y x = 1 := (hsymm y x).trans hxy
    have henergy : star d ⬝ᵥ (A *ᵥ d) = 0 := by
      simp [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
        A, d, s, hdiag, hxy, hyx]
    have hnull := congrFun (hA.dotProduct_mulVec_zero_iff.mp henergy) (2 : Fin 3)
    apply sub_eq_zero.mp
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, A, d, s,
      hsymm z x, hsymm z y, ← sub_eq_add_neg] using hnull
  · intro hrow
    exact (hrow y).trans (hdiag y)

#print axioms unit_fidelity_iff_reading_eq

end D5.S3.Quantum.AURICOmega.UnitFidelityReadingRows
