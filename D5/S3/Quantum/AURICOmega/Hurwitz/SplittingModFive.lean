/- GID: D5/S3/Quantum/AURICOmega/Hurwitz/SplittingModFive
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Hurwitz/SplittingModFive
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: An explicit ring homomorphism sends the integer quaternions onto the two by two matrices over the field with five elements, with the classes modulo five as fibres. -/

module
prelude
public import OmegaMath.Harmonic.HurwitzFreeGroup.SplitRing

/-! The splitting of the integer Hamilton quaternions modulo five.

The map `quaternionSplit5` sends `w + xi + yj + zk` to the matrix with rows `(w + 2x, y + 2z)` and
`(2z - y, w - 2x)`, with entries reduced modulo five. It uses that the square of two is minus one
modulo five. The type `Matrix5` holds the two by two matrices of residues modulo five.

The theorems apply proofs from `Omega.Hurwitz.FreeGroup` of OmegaMath, in the modules `Split5` and
`SplitRing`.
-/

public section

namespace D5.S3.Quantum.AURICOmega.Hurwitz.SplittingModFive

open Omega
open Omega.Hurwitz
open Omega.Hurwitz.FreeGroup

/-- The splitting is a ring homomorphism. It preserves sums, products, zero and one. -/
theorem splitting_ring_homomorphism :
    Omega.And (∀ p q : Quaternion, Omega.Eq (quaternionSplit5 (p.add q))
        ((quaternionSplit5 p).add (quaternionSplit5 q)))
      (Omega.And (∀ p q : Quaternion, Omega.Eq (quaternionSplit5 (p.mul q))
          ((quaternionSplit5 p).mul (quaternionSplit5 q)))
        (Omega.And (Omega.Eq (quaternionSplit5 Quaternion.zero) Matrix5.zero)
          (Omega.Eq (quaternionSplit5 Quaternion.one) matrixOne))) :=
  Omega.And.intro quaternionSplit5_add
    (Omega.And.intro quaternionSplit5_mul
      (Omega.And.intro quaternionSplit5_zero quaternionSplit5_one))

/-- The splitting is surjective, and its fibres are the classes modulo five. The integer quaternion
`splitPreimage A` is sent to `A`. Two quaternions have the same image exactly when they differ by
five times an integer quaternion, and the image is the zero matrix exactly when all four coordinates
are divisible by five. With the previous theorem, the ring of integer quaternions modulo five is
isomorphic to the ring of two by two matrices over the field with five elements. -/
theorem splitting_surjective_fibres :
    Omega.And (∀ A : Matrix5, Omega.Eq (quaternionSplit5 (splitPreimage A)) A)
      (Omega.And (∀ p q : Quaternion,
          Omega.Iff (Omega.Eq (quaternionSplit5 p) (quaternionSplit5 q)) (CongruentModFive p q))
        (∀ q : Quaternion,
          Omega.Iff (Omega.Eq (quaternionSplit5 q) Matrix5.zero) (AllDivisibleByFive q))) :=
  Omega.And.intro quaternionSplit5_preimage
    (Omega.And.intro quaternionSplit5_eq_iff quaternionSplit5_eq_zero_iff)

/-- The invariants of a quaternion are the invariants of its matrix. Modulo five, the determinant is
the squared norm and the trace is twice the scalar coordinate. The conjugate quaternion is sent to
the adjugate matrix. -/
theorem splitting_norm_trace_conjugate (q : Quaternion) :
    Omega.And (Omega.Eq (quaternionSplit5 q).det (Residue.ofInt (Omega.Int.ofNat q.normSq)))
      (Omega.And
        (Omega.Eq (quaternionSplit5 q).trace (Residue.ofInt (Omega.Int.two.mul q.w)))
        (Omega.Eq (quaternionSplit5 q.conj) (quaternionSplit5 q).adj)) :=
  Omega.And.intro (quaternionSplit5_det q)
    (Omega.And.intro (quaternionSplit5_trace q) (quaternionSplit5_conj q))

end D5.S3.Quantum.AURICOmega.Hurwitz.SplittingModFive
