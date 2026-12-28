/- GID: D5/S3/Quantum/AURICOmega/Hurwitz/WordRotationDenominator
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Hurwitz/WordRotationDenominator
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: A word in the six norm-five quaternions is reduced exactly when five to its length is the exact denominator of its rotation matrix. -/

module
prelude
public import OmegaMath.Harmonic.HurwitzFreeGroup.RotationDenominator

/-! The rotation matrices of words in the six integer quaternions of squared norm five.

The product `p` of a word acts on space by `v ↦ p v p⁻¹`. The integer matrix `adjointMatrixNum p` is
the matrix of `v ↦ p v p*`, where `p*` is the conjugate, and `adjointMatrix p` is the rotation
matrix. It stores that integer matrix over the squared norm of `p`. A word is reduced when no letter
is followed by its conjugate.

The theorems apply proofs from `Omega.Hurwitz.FreeGroup` of OmegaMath, in the module
`RotationDenominator`.
-/

public section

namespace D5.S3.Quantum.AURICOmega.Hurwitz.WordRotationDenominator

open Omega
open Omega.Hurwitz
open Omega.Hurwitz.FreeGroup
open Omega.Geometry.Cayley3D (adjointMatrixNum adjointMatrix)

/-- The scaled rotation has rank at most one modulo five. For the word with first letter `g` and
remaining letters `w`, five to the word length times the rotation matrix is congruent modulo five to
the product of the junction scalars times the column of the first letter times the row of the last
letter. A junction scalar is the row of a letter times the column of the next letter. The product of
the junction scalars is nonzero modulo five exactly when the word is reduced. -/
theorem scaled_rotation_rank_one (g : Generator) (w : Word) :
    Omega.And
      (Omega.Eq (Rotation5.reduce (adjointMatrixNum (evalQuat (Word.cons g w))))
        (Rotation5.outer (junctionProduct g w) (rotationColumn g)
          (rotationRow (lastLetter g w))))
      (Omega.Iff (Omega.Not (Omega.Eq (junctionProduct g w) Residue.zero))
        (IsReduced (Word.cons g w))) :=
  Omega.And.intro (word_rotation_rank_one g w) (junctionProduct_ne_zero_iff g w)

/-- The exact denominator. The rotation matrix of a word of length `L` is an integer matrix over the
denominator `5 ^ L`. The word is reduced exactly when, for every natural number `d`, the matrix `d`
times the rotation is integral if and only if `5 ^ L` divides `d`. The empty word is included. -/
theorem reduced_iff_exact_denominator (w : Word) :
    Omega.And (Omega.Eq (adjointMatrix (evalQuat w)).den (powFive w.length))
      (Omega.Iff (IsReduced w)
        (∀ d : Omega.Nat, Omega.Iff ((adjointMatrix (evalQuat w)).Clears d)
          (Omega.Arithmetic.Dvd (powFive w.length) d))) :=
  Omega.And.intro (word_rotation_den w)
    (Omega.Iff.intro (reduced_word_rotation_clears_iff w)
      (fun exact => (Omega.Hurwitz.FreeGroup.reduced_iff_exact_denominator w).mpr
        (fun d => (exact d).mp)))

end D5.S3.Quantum.AURICOmega.Hurwitz.WordRotationDenominator
