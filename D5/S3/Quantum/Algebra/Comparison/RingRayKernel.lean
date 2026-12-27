/- GID: D5/S3/Quantum/Algebra/Comparison/RingRayKernel
   generality: G
   mirror-B: D5/B/S3/Quantum/Algebra/Comparison/RingRayKernel
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Over any commutative ring, twice the kernel of the circle orbits of quaternions is the product of the norms plus the dot product of the Hopf images, and the kernel is the squared modulus of the pairing of two complex spinors and the trace of the product of their projections. -/

module
prelude
public import OmegaMath.Algebra.Quaternion.HopfKernel

/-! The kernel `⟨x, y⟩² + ⟨x, y i⟩²` of quaternions over an arbitrary commutative ring.

A commutative ring is given by its operations `r` and a congruence relation `r.eqv` that plays the
part of equality and up to which the laws hold. A quaternion has four coordinates in this ring, the
Hopf image of `x` is `x i x̄`, and the spinor of `x = x₀ + x₁ i + x₂ j + x₃ k` is the pair
`(x₀ + x₁ i, -x₂ + x₃ i)` of complex numbers with coordinates in the ring. The projection of a
spinor `s` is the matrix `s s†`, before any division by the squared norm. No element need be
invertible, two included, and `-1` may be a square.

The theorems apply proofs from `Omega.RingQuaternion` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Quantum.Algebra.Comparison.RingRayKernel

open Omega
open Omega.RingQuaternion (Complex ComplexMatrix)

variable {A : Type} {relation : A → A → Prop} {r : CommRingOps A relation}

/-- The Hopf image `x i x̄` is a pure quaternion of squared norm `|x|⁴`, and
`2 (⟨x, y⟩² + ⟨x, y i⟩²) = |x|² |y|² + ⟨x i x̄, y i ȳ⟩`. For quaternions of norm one the kernel is
therefore half of one plus the dot product of the Hopf images. -/
theorem two_ray_kernel_eq_hopf (law : r.Laws) (x y : RingQuaternion A) :
    Omega.And (r.eqv (RingQuaternion.hopf r x).w r.zero)
      (Omega.And
        (r.eqv (RingQuaternion.normSq r (RingQuaternion.hopf r x))
          (r.square (RingQuaternion.normSq r x)))
        (r.eqv (r.mul r.two (RingQuaternion.rayKernel r x y))
          (r.add (r.mul (RingQuaternion.normSq r x) (RingQuaternion.normSq r y))
            (RingQuaternion.dot r (RingQuaternion.hopf r x) (RingQuaternion.hopf r y))))) :=
  Omega.And.intro (RingQuaternion.hopf_pure law x)
    (Omega.And.intro (RingQuaternion.normSq_hopf law x) (RingQuaternion.two_mul_rayKernel law x y))

/-- The kernel `⟨x, y⟩² + ⟨x, y i⟩²` is the squared modulus of the Hermitian pairing of the spinors
of `x` and `y`. It is also the trace of the product of the two projections, and this trace has
imaginary part zero. -/
theorem ray_kernel_eq_spinor_pairing (law : r.Laws) (x y : RingQuaternion A) :
    Omega.And
      (r.eqv
        (Complex.normSq r
          (RingQuaternion.pairing r (RingQuaternion.spinor r x) (RingQuaternion.spinor r y)))
        (RingQuaternion.rayKernel r x y))
      (Complex.Equiv r
        (ComplexMatrix.trace r
          (ComplexMatrix.mul r (RingQuaternion.projection r (RingQuaternion.spinor r x))
            (RingQuaternion.projection r (RingQuaternion.spinor r y))))
        ⟨RingQuaternion.rayKernel r x y, r.zero⟩) :=
  Omega.And.intro (RingQuaternion.normSq_pairing_spinor law x y)
    (RingQuaternion.trace_projection_mul law x y)

/-- The spinor of `x i` is `i` times the spinor of `x`. The projection `P` of the spinor of `x` is
Hermitian, has trace `|x|²` and satisfies `P² = |x|² P`. -/
theorem spinor_projection_laws (law : r.Laws) (x : RingQuaternion A) :
    Omega.And
      (Omega.And
        (Complex.Equiv r
          (RingQuaternion.spinor r (RingQuaternion.mul r x (RingQuaternion.unitI r))).up
          (Complex.mul r ⟨r.zero, r.one⟩ (RingQuaternion.spinor r x).up))
        (Complex.Equiv r
          (RingQuaternion.spinor r (RingQuaternion.mul r x (RingQuaternion.unitI r))).down
          (Complex.mul r ⟨r.zero, r.one⟩ (RingQuaternion.spinor r x).down)))
      (Omega.And
        (ComplexMatrix.Equiv r
          (ComplexMatrix.adjoint r (RingQuaternion.projection r (RingQuaternion.spinor r x)))
          (RingQuaternion.projection r (RingQuaternion.spinor r x)))
        (Omega.And
          (Complex.Equiv r
            (ComplexMatrix.trace r (RingQuaternion.projection r (RingQuaternion.spinor r x)))
            ⟨RingQuaternion.normSq r x, r.zero⟩)
          (ComplexMatrix.Equiv r
            (ComplexMatrix.mul r (RingQuaternion.projection r (RingQuaternion.spinor r x))
              (RingQuaternion.projection r (RingQuaternion.spinor r x)))
            (ComplexMatrix.scale r (RingQuaternion.normSq r x)
              (RingQuaternion.projection r (RingQuaternion.spinor r x)))))) :=
  Omega.And.intro (RingQuaternion.spinor_mul_unitI law x) (RingQuaternion.projection_spinor law x)

end D5.S3.Quantum.Algebra.Comparison.RingRayKernel
