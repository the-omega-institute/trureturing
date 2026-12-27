/- GID: D5/S3/Algebra/AxisAffineMaps/CommutingMaps
   generality: G
   mirror-B: D5/B/S3/Algebra/AxisAffineMaps/CommutingMaps
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Two idempotent axiswise affine maps over an arbitrary ring commute exactly when their multipliers commute and their images meet, and four statements about all idempotent maps each hold exactly when idempotent ring elements are central; two different elements e and f with e f = f and f e = e give two idempotent maps with the same image that do not commute. -/

module
prelude
public import OmegaMath.Algebra.Ring.AxisAffine.Commute
public import OmegaMath.Algebra.Ring.AxisAffine.Witnesses

/-! When idempotent maps `x ↦ a x + b` commute.

The maps are computed on each axis separately, with coefficients in a ring whose product need not
commute. The ring is given by its operations `R` and a relation `R.eqv` that plays the part of
equality. `ι` is any type of axes, finite or not. The product of maps is
`(a, b) ⋆ (c, d) = (a c, a d + b)`, and a map is idempotent when `P ⋆ P = P`. `InRange R P x` says
that `x` is a value of `P`, `SameRange R P Q` that `P` and `Q` have the same values, and
`Meets R P Q` that they have a common value. `R.CentralIdempotents` says that every element equal to
its square commutes with every element. `scale R ι e` multiplies every coordinate by `e`.

The theorems apply proofs from `Omega.AxisAffine` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Algebra.AxisAffineMaps.CommutingMaps

open Omega
open Omega.AxisAffine (comp Same Idempotent InRange Meets SameRange scale)

universe u v

variable {ι : Type v} {A : Type u} {relation : A → A → Prop} {R : RingOps A relation}

/-- Two idempotent maps `P` and `Q` commute exactly when their multipliers commute on every axis and
their images have a common point. When the multipliers commute on every axis, the images have a
common point exactly when the image of `P ⋆ Q` is the intersection of the two images. -/
theorem commute_iff_images_meet (law : R.Laws) {P Q : AxisAffine ι A}
    (idempotentP : Idempotent R P) (idempotentQ : Idempotent R Q) :
    Omega.And
      (Omega.Iff (Same R (comp R P Q) (comp R Q P))
        (Omega.And
          (∀ i, R.eqv (R.mul (P.mult i) (Q.mult i)) (R.mul (Q.mult i) (P.mult i)))
          (Meets R P Q)))
      ((∀ i, R.eqv (R.mul (P.mult i) (Q.mult i)) (R.mul (Q.mult i) (P.mult i))) →
        Omega.Iff (Meets R P Q)
          (∀ x, Omega.Iff (InRange R (comp R P Q) x)
            (Omega.And (InRange R P x) (InRange R Q x)))) :=
  Omega.And.intro (AxisAffine.commute_iff law idempotentP idempotentQ)
    (AxisAffine.meets_iff_range_comp law idempotentP idempotentQ)

/-- Let there be at least one axis. Each of the following statements about all idempotent maps `P`
and `Q` holds exactly when every idempotent element of the ring commutes with every element. If `P`
and `Q` have the same image, they are the same map. If their images have a common point, they
commute. The product `P ⋆ Q` is idempotent. The products satisfy `P ⋆ Q ⋆ P = P ⋆ Q`. -/
theorem central_idempotents_equivalences (law : R.Laws) (axis : Omega.Nonempty ι) :
    Omega.And
      (Omega.Iff R.CentralIdempotents
        (∀ P Q : AxisAffine ι A, Idempotent R P → Idempotent R Q →
          SameRange R P Q → Same R P Q))
      (Omega.And
        (Omega.Iff R.CentralIdempotents
          (∀ P Q : AxisAffine ι A, Idempotent R P → Idempotent R Q →
            Meets R P Q → Same R (comp R P Q) (comp R Q P)))
        (Omega.And
          (Omega.Iff R.CentralIdempotents
            (∀ P Q : AxisAffine ι A, Idempotent R P → Idempotent R Q →
              Idempotent R (comp R P Q)))
          (Omega.Iff R.CentralIdempotents
            (∀ P Q : AxisAffine ι A, Idempotent R P → Idempotent R Q →
              Same R (comp R (comp R P Q) P) (comp R P Q))))) :=
  AxisAffine.central_idempotents_tfae law axis

/-- Let there be at least one axis, and let `e` and `f` be different ring elements with `e f = f`
and `f e = e`. Multiplying every coordinate by `e` and multiplying every coordinate by `f` are two
idempotent maps with the same image. The image of their product is the intersection of the two
images, but the maps do not commute. Hence the condition on the multipliers in
`commute_iff_images_meet` cannot be dropped. -/
theorem same_image_without_commuting (law : R.Laws) (axis : Omega.Nonempty ι) {e f : A}
    (left : R.eqv (R.mul e f) f) (right : R.eqv (R.mul f e) e)
    (different : Omega.Not (R.eqv e f)) :
    Omega.And
      (Omega.And (Idempotent R (scale R ι e)) (Idempotent R (scale R ι f)))
      (Omega.And (SameRange R (scale R ι e) (scale R ι f))
        (Omega.And
          (∀ x, Omega.Iff (InRange R (comp R (scale R ι e) (scale R ι f)) x)
            (Omega.And (InRange R (scale R ι e) x) (InRange R (scale R ι f) x)))
          (Omega.Not (Same R (comp R (scale R ι e) (scale R ι f))
            (comp R (scale R ι f) (scale R ι e)))))) :=
  AxisAffine.same_image_not_commuting law axis left right different

end D5.S3.Algebra.AxisAffineMaps.CommutingMaps
