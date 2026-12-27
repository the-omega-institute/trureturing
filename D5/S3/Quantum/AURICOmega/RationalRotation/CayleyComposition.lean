/- GID: D5/S3/Quantum/AURICOmega/RationalRotation/CayleyComposition
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RationalRotation/CayleyComposition
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The rational Cayley transform is a bijection onto the rational rotations of trace different from minus one, two Cayley matrices compose by the rule of Rodrigues exactly when their parameters do not have dot product one, and every rational half-turn is a product of two Cayley matrices. -/

module
prelude
public import OmegaMath.Geometry.Cayley3D.Composition

/-! The inverse and the composition law of the Cayley transform on rational three-vectors.

For a rational vector `s` let `X` be the skew matrix with `X v = s × v`. The matrix `Cayley s` is
`(I - X)⁻¹ (I + X)`, written over the common denominator `d² + n·n` for `s = n / d`. A rational
matrix is stored as an integer matrix with a positive integer denominator, and `RatMat3.Equiv` and
`RatVec3.Equiv` are equality after clearing denominators. `SpecialOrthogonal` says that the
transpose is a left inverse and that the determinant is one.

The theorems apply proofs from `Omega.Geometry.Cayley3D` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Quantum.AURICOmega.RationalRotation.CayleyComposition

open Omega Omega.Geometry.Cayley3D

/-- The transform `cayleyInverse r`, which divides the vector of the skew part `r - rᵀ` by
`1 + tr r`, inverts the Cayley transform on both sides. It returns the parameter `s` of every Cayley
matrix, and it gives a parameter of every rational special orthogonal matrix with trace different
from minus one. A rational matrix is a Cayley matrix exactly when it is special orthogonal and its
trace is not minus one. Traces are compared over the denominator of `r`. -/
theorem cayley_transform_inverse :
    Omega.And (∀ s : RatVec3, RatVec3.Equiv (cayleyInverse (Cayley s)) s)
      (Omega.And
        (∀ r : RatMat3, r.SpecialOrthogonal →
          Omega.Not (Omega.Eq ((Omega.Int.ofNat r.den).add r.num.trace) Omega.Int.zero) →
            RatMat3.Equiv (Cayley (cayleyInverse r)) r)
        (∀ r : RatMat3,
          Omega.Iff (Omega.Exists (fun s : RatVec3 => RatMat3.Equiv (Cayley s) r))
            (Omega.And r.SpecialOrthogonal
              (Omega.Not
                (Omega.Eq ((Omega.Int.ofNat r.den).add r.num.trace) Omega.Int.zero))))) :=
  Omega.And.intro cayleyInverse_cayley
    (Omega.And.intro cayley_cayleyInverse exists_cayley_iff)

/-- The composition law of Rodrigues. When the dot product of the rational vectors `a` and `b` is
not one, the product of their Cayley matrices is the Cayley matrix of
`(a + b + a × b) / (1 - a·b)`. When the dot product is one, the product is not a Cayley matrix. -/
theorem rodrigues_composition (a b : RatVec3) :
    Omega.And
      (Omega.Not (IntRatio.Equivalent (a.dot3 b) (IntRatio.ofInt Omega.Int.one)) →
        RatMat3.Equiv ((Cayley a).mul (Cayley b)) (Cayley (gibbsCompose a b)))
      (Omega.Iff
        (Omega.Exists (fun c : RatVec3 => RatMat3.Equiv (Cayley c) ((Cayley a).mul (Cayley b))))
        (Omega.Not (IntRatio.Equivalent (a.dot3 b) (IntRatio.ofInt Omega.Int.one)))) :=
  Omega.And.intro (cayley_mul a b) (exists_cayley_mul_iff a b)

/-- The half-turn `2 n nᵀ / (n·n) - I` about a rational axis `n` that is not zero is the product of
the Cayley matrices of `n` and of `n / (n·n)`. -/
theorem half_turn_factorization (n : RatVec3) (nonzero : n.num.pure.Nonzero) :
    RatMat3.Equiv ((Cayley n).mul (Cayley (sphereInverse n))) (halfTurn n.num) :=
  cayley_mul_sphereInverse n nonzero

end D5.S3.Quantum.AURICOmega.RationalRotation.CayleyComposition
