/- GID: D5/S3/Quantum/AURICOmega/RationalSpinor/AdjointFiber
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RationalSpinor/AdjointFiber
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Two nonzero integer quaternions rotate the first two axes identically exactly when they span the same rational ray. -/

module
prelude
public import OmegaMath.Geometry.Cayley3D.Adjoint

/-! The fibers of the rational adjoint action of integer quaternions.

The theorem applies a proof from `Omega.Geometry.Cayley3D` of OmegaMath. For a quaternion `p` that
is not zero, `Ad p v` is the vector `p v p̄ / |p|²`, and `RatVec3.Equiv` is equality of rational
vectors after clearing the positive denominators.
-/

namespace D5.S3.Quantum.AURICOmega.RationalSpinor.AdjointFiber

open Omega Omega.Geometry.Cayley3D

/-- For integer quaternions `a` and `b`, neither of which is zero, the adjoint rotations agree on
the axes `(1, 0, 0)` and `(0, 1, 0)` exactly when `k a = l b` for some integers `k` and `l` that are
not zero. This last condition is `Ternion.RayEquiv a b`. -/
public theorem adjoint_two_axes_iff_ray_equiv (a b : Quaternion) (ha : a.Nonzero)
    (hb : b.Nonzero) :
    Omega.Iff
      (Omega.And
        (RatVec3.Equiv (Ad a (RatVec3.ofInt ⟨Omega.Int.one, Omega.Int.zero, Omega.Int.zero⟩))
          (Ad b (RatVec3.ofInt ⟨Omega.Int.one, Omega.Int.zero, Omega.Int.zero⟩)))
        (RatVec3.Equiv (Ad a (RatVec3.ofInt ⟨Omega.Int.zero, Omega.Int.one, Omega.Int.zero⟩))
          (Ad b (RatVec3.ofInt ⟨Omega.Int.zero, Omega.Int.one, Omega.Int.zero⟩))))
      (Ternion.RayEquiv a b) :=
  Omega.Geometry.Cayley3D.ad_two_axes_iff_ray_equiv a b ha hb

end D5.S3.Quantum.AURICOmega.RationalSpinor.AdjointFiber
