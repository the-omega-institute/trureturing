/- GID: D5/S3/Algebra/QuadraticNormOne/CayleyKernelRange
   generality: G
   mirror-B: D5/B/S3/Algebra/QuadraticNormOne/CayleyKernelRange
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The kernel and the range of the quotient of an element by its conjugate in a quadratic algebra over any field with decidable zero, for every discriminant and every characteristic. -/

module
prelude
public import OmegaMath.Algebra.QuadraticExt.CayleyMap

/-! The map `z ↦ z / z̄` when the discriminant may be zero.

A field is given by its operations `f`, a relation `f.ring.eqv` that plays the part of equality and
an inverse. `f.ring.DecidableZero` says that every element is zero or not zero. The algebra consists
of the elements `x + y t` with `t² = b t + c`. The conjugate of `x + y t` is `x + b y - y t`, its
norm is `x² + b x y - c y²`, and the discriminant is `b² + 4 c`. The Cayley map sends `z` to
`z² / N(z)`, which is `z / z̄` at every invertible `z`. `ofScalar` reads a field element as an
element of the algebra.

The theorems apply proofs from `Omega.QuadPoly` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Algebra.QuadraticNormOne.CayleyKernelRange

open Omega
open Omega.QuadPoly (Equivalent IsUnit norm cayley discriminant ofScalar)

variable {A : Type} {relation : A → A → Prop} {b c : A} {f : FieldOps A relation}

/-- An invertible `z` has the Cayley value one exactly when it is a nonzero scalar, or when `2 = 0`
and `b = 0` in the field. The elements with value one are exactly the nonzero scalars if and only
if `2 = 0` and `b = 0` do not both hold. -/
theorem kernel_iff (law : f.Laws) (decidable : f.ring.DecidableZero) :
    Omega.And
      (∀ z : QuadPoly A b c, IsUnit f.ring z →
        Omega.Iff (Equivalent f.ring (cayley f z) (QuadPoly.one f.ring))
          (Omega.Or
            (Omega.Exists fun s => Omega.And (Omega.Not (f.ring.eqv s f.ring.zero))
              (Equivalent f.ring z (ofScalar f.ring s)))
            (Omega.And (f.ring.eqv f.ring.two f.ring.zero) (f.ring.eqv b f.ring.zero))))
      (Omega.Iff
        (∀ z : QuadPoly A b c, IsUnit f.ring z →
          Omega.Iff (Equivalent f.ring (cayley f z) (QuadPoly.one f.ring))
            (Omega.Exists fun s => Omega.And (Omega.Not (f.ring.eqv s f.ring.zero))
              (Equivalent f.ring z (ofScalar f.ring s))))
        (Omega.Not
          (Omega.And (f.ring.eqv f.ring.two f.ring.zero) (f.ring.eqv b f.ring.zero)))) :=
  Omega.And.intro (fun _ unit => QuadPoly.mem_ker_cayley_iff law decidable unit)
    (QuadPoly.cayley_ker_eq_scalars_iff law decidable)

/-- An element `w` is the Cayley value of an invertible element exactly when its norm is one and
either `1 + w` is invertible, or `w = -1` and the discriminant is nonzero or `2 = 0` in the
field. -/
theorem range_iff (law : f.Laws) (decidable : f.ring.DecidableZero) (w : QuadPoly A b c) :
    Omega.Iff
      (Omega.Exists fun z => Omega.And (IsUnit f.ring z) (Equivalent f.ring (cayley f z) w))
      (Omega.And (f.ring.eqv (norm f.ring w) f.ring.one)
        (Omega.Or (IsUnit f.ring (QuadPoly.add f.ring (QuadPoly.one f.ring) w))
          (Omega.And
            (Equivalent f.ring w (QuadPoly.neg f.ring (QuadPoly.one f.ring)))
            (Omega.Or
              (Omega.Not (f.ring.eqv (discriminant f.ring b c) f.ring.zero))
              (f.ring.eqv f.ring.two f.ring.zero))))) :=
  QuadPoly.mem_range_cayley_iff law decidable w

/-- Every element of norm one is the Cayley value of an invertible element exactly when the
discriminant is nonzero, or when `2 = 0` in the field and `c` is not a square. -/
theorem surjective_iff (law : f.Laws) (decidable : f.ring.DecidableZero) :
    Omega.Iff
      (∀ w : QuadPoly A b c, f.ring.eqv (norm f.ring w) f.ring.one →
        Omega.Exists fun z => Omega.And (IsUnit f.ring z) (Equivalent f.ring (cayley f z) w))
      (Omega.Or (Omega.Not (f.ring.eqv (discriminant f.ring b c) f.ring.zero))
        (Omega.And (f.ring.eqv f.ring.two f.ring.zero)
          (Omega.Not (Omega.Exists fun s => f.ring.eqv (f.ring.square s) c)))) :=
  QuadPoly.cayley_surjective_iff law decidable

end D5.S3.Algebra.QuadraticNormOne.CayleyKernelRange
