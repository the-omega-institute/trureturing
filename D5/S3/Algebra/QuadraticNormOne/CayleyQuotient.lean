/- GID: D5/S3/Algebra/QuadraticNormOne/CayleyQuotient
   generality: G
   mirror-B: D5/B/S3/Algebra/QuadraticNormOne/CayleyQuotient
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: In a quadratic algebra over a field with nonzero discriminant the quotient of an element by its conjugate identifies the invertible elements up to nonzero scalars with the elements of norm one, with an explicit inverse. -/

module
prelude
public import OmegaMath.Algebra.QuadraticExt.CayleyMap

/-! The map `z ↦ z / z̄` on a quadratic algebra over a field.

A field is given by its operations `f`, a relation `f.ring.eqv` that plays the part of equality and
an inverse. Nothing is said about the inverse of zero. `f.ring.DecidableZero` says that every
element is zero or not zero. It is written as a hypothesis wherever a proof splits into these two
cases. The exact finite ratios, compared by value, are an example. For them OmegaMath proves this
hypothesis.

The algebra consists of the elements `x + y t` with `t² = b t + c`, compared coordinate by
coordinate. The conjugate of `x + y t` is `x + b y - y t`, its norm is `x² + b x y - c y²`, and the
discriminant is `b² + 4 c`. The Cayley map sends `z` to `z² / N(z)`, which is `z / z̄` at every
invertible `z`. `generatorGap` is the element `t - t̄ = 2 t - b`.

The theorems apply proofs from `Omega.QuadPoly` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Algebra.QuadraticNormOne.CayleyQuotient

open Omega
open Omega.QuadPoly (Equivalent IsUnit norm conj cayley discriminant generatorGap scale)

variable {A : Type} {relation : A → A → Prop} {b c : A} {f : FieldOps A relation}

/-- An element of the algebra is invertible exactly when its norm is not zero. Its norm is one
exactly when its product with its conjugate is one. -/
theorem units_and_norm_one (law : f.Laws) (z : QuadPoly A b c) :
    Omega.And
      (Omega.Iff (IsUnit f.ring z)
        (Omega.Not (f.ring.eqv (norm f.ring z) f.ring.zero)))
      (Omega.Iff (f.ring.eqv (norm f.ring z) f.ring.one)
        (Equivalent f.ring (QuadPoly.mul f.ring z (conj f.ring z)) (QuadPoly.one f.ring))) :=
  Omega.And.intro (QuadPoly.isUnit_iff_norm_ne_zero law z)
    (QuadPoly.norm_eq_one_iff_mul_conj law.ring z)

/-- Let the discriminant be nonzero. For invertible `z` the Cayley value has norm one and is the
quotient of `z` by its conjugate. The map is multiplicative on invertible elements. Two invertible
elements have the same value exactly when they differ by a nonzero scalar. If every element of the
field is zero or not zero, every element of norm one is a value. The preimages are explicit. For
`w` of norm one other than `-1`, the element `1 + w` is invertible and has the value `w`, and
`t - t̄` is invertible and has the value `-1`. -/
theorem cayley_quotient (law : f.Laws)
    (nonzero : Omega.Not (f.ring.eqv (discriminant f.ring b c) f.ring.zero)) :
    Omega.And
      (∀ z : QuadPoly A b c, IsUnit f.ring z →
        Omega.And (f.ring.eqv (norm f.ring (cayley f z)) f.ring.one)
          (Equivalent f.ring (QuadPoly.mul f.ring (cayley f z) (conj f.ring z)) z))
      (Omega.And
        (∀ z w : QuadPoly A b c, IsUnit f.ring z → IsUnit f.ring w →
          Equivalent f.ring (cayley f (QuadPoly.mul f.ring z w))
            (QuadPoly.mul f.ring (cayley f z) (cayley f w)))
        (Omega.And
          (∀ z w : QuadPoly A b c, IsUnit f.ring z → IsUnit f.ring w →
            Omega.Iff (Equivalent f.ring (cayley f z) (cayley f w))
              (Omega.Exists fun s => Omega.And (Omega.Not (f.ring.eqv s f.ring.zero))
                (Equivalent f.ring z (scale f.ring s w))))
          (Omega.And
            (f.ring.DecidableZero → ∀ w : QuadPoly A b c,
              f.ring.eqv (norm f.ring w) f.ring.one →
                Omega.Exists fun z => Omega.And (IsUnit f.ring z)
                  (Equivalent f.ring (cayley f z) w))
            (Omega.And
              (∀ w : QuadPoly A b c, f.ring.eqv (norm f.ring w) f.ring.one →
                Omega.Not (Equivalent f.ring w (QuadPoly.neg f.ring (QuadPoly.one f.ring))) →
                  Omega.And (IsUnit f.ring (QuadPoly.add f.ring (QuadPoly.one f.ring) w))
                    (Equivalent f.ring
                      (cayley f (QuadPoly.add f.ring (QuadPoly.one f.ring) w)) w))
              (Omega.And (IsUnit f.ring (generatorGap (b := b) (c := c) f.ring))
                (Equivalent f.ring (cayley f (generatorGap (b := b) (c := c) f.ring))
                  (QuadPoly.neg f.ring (QuadPoly.one f.ring)))))))) :=
  QuadPoly.cayley_quotient_equiv law nonzero

end D5.S3.Algebra.QuadraticNormOne.CayleyQuotient
