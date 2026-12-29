/- GID: D5/S3/Algebra/AxisAffineMaps/MapsThroughPoint
   generality: G
   mirror-B: D5/B/S3/Algebra/AxisAffineMaps/MapsThroughPoint
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Over a ring with central idempotent elements these elements form a Boolean algebra, and the idempotent axiswise affine maps fixing a given point correspond to the families of them, with composition as meet and sums of images as join. -/

module
prelude
public import OmegaMath.Algebra.Ring.AxisAffine.Through

/-! Idempotent ring elements, and the idempotent maps `x ↦ a x + b` that fix a given point.

The coefficients lie in a ring given by its operations `R` and a relation `R.eqv` that plays the
part of equality. `R.CentralIdempotents` says that every element equal to its square commutes with
every element. In a commutative ring this always holds. Idempotent elements have the meet `e f`, the
join `e + f - e f`, written `R.join e f`, the complement `1 - e` and the order `e f = e`.

`ι` is any type of axes, finite or not. The map through the point `c` with the multipliers `e` is
`(e, (1 - e) c)` on each axis, written `through R c e`. The product of maps is
`(a, b) ⋆ (c, d) = (a c, a d + b)`, and `InRange R P x` says that `x` is a value of `P`.

The theorems apply proofs from `Omega.RingOps` and `Omega.AxisAffine` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Algebra.AxisAffineMaps.MapsThroughPoint

open Omega
open Omega.AxisAffine (act comp Same SamePoint Idempotent InRange through AxisIdempotent)

universe u v

variable {ι : Type v} {A : Type u} {relation : A → A → Prop} {R : RingOps A relation}

/-- Idempotent elements form a Boolean algebra when they are central. For idempotent `e` and `f`
the meet `e f`, the join `e + f - e f` and the complement `1 - e` are idempotent. The relation
`e f = e` is a partial order, `e f` is the greatest lower bound and `e + f - e f` the least upper
bound, the meet distributes over the join, the meet of `e` and `1 - e` is zero and their join is
one. Zero and one are idempotent, zero is the least and one the greatest element. In the comparisons
with a third element `g` and in the distributive law `g` may be any element of the ring. -/
theorem idempotent_elements_boolean (law : R.Laws) (central : R.CentralIdempotents) {e f g : A}
    (idempotentE : R.IsIdempotent e) (idempotentF : R.IsIdempotent f) :
    Omega.And
      (Omega.And
        (Omega.And (R.IsIdempotent R.zero) (R.IsIdempotent R.one))
        (Omega.And (R.eqv (R.mul R.zero e) R.zero) (R.eqv (R.mul e R.one) e)))
      (Omega.And
        (Omega.And (R.IsIdempotent (R.mul e f))
          (Omega.And (R.IsIdempotent (R.join e f)) (R.IsIdempotent (R.sub R.one e))))
        (Omega.And
          (Omega.And (R.eqv (R.mul e e) e)
            (Omega.And (R.eqv (R.mul e f) e → R.eqv (R.mul f e) f → R.eqv e f)
              (R.eqv (R.mul e f) e → R.eqv (R.mul f g) f → R.eqv (R.mul e g) e)))
          (Omega.And
            (Omega.Iff (R.eqv (R.mul g (R.mul e f)) g)
              (Omega.And (R.eqv (R.mul g e) g) (R.eqv (R.mul g f) g)))
            (Omega.And
              (Omega.Iff (R.eqv (R.mul (R.join e f) g) (R.join e f))
                (Omega.And (R.eqv (R.mul e g) e) (R.eqv (R.mul f g) f)))
              (Omega.And
                (R.eqv (R.mul e (R.join f g)) (R.join (R.mul e f) (R.mul e g)))
                (Omega.And (R.eqv (R.mul e (R.sub R.one e)) R.zero)
                  (R.eqv (R.join e (R.sub R.one e)) R.one))))))) :=
  ⟨⟨⟨law.isIdempotent_zero, law.isIdempotent_one⟩, law.zero_mul e, law.mul_one e⟩,
    law.idempotents_boolean central idempotentE idempotentF⟩

/-- Let the idempotent elements be central, and fix a point `c`. Sending a family `e` of idempotent
elements, one on each axis, to the map `(e, (1 - e) c)` is a bijection onto the idempotent maps that
fix `c`. The product of the maps of `e` and `f` is the map of `e f`, and the map of `1 - e` is
`(1 - e, e c)`. The relation `e f = e` on every axis holds exactly when the image of the map of `e`
is contained in the image of the map of `f`. The image of the map of `e f` is the intersection of
the two images, and the image of the map of `e + f - e f` consists of the points `x + y - c` with
`x` in the first and `y` in the second image. -/
theorem maps_through_point_boolean (law : R.Laws) (central : R.CentralIdempotents) (c : ι → A) :
    Omega.And
      (Omega.And
        (∀ e, AxisIdempotent R e →
          Omega.And (Idempotent R (through R c e)) (SamePoint R (act R (through R c e) c) c))
        (Omega.And
          (∀ e f, Omega.Iff (Same R (through R c e) (through R c f)) (SamePoint R e f))
          (∀ P, Idempotent R P → SamePoint R (act R P c) c →
            Omega.Exists fun e => Omega.And (AxisIdempotent R e) (Same R (through R c e) P))))
      (∀ e f, AxisIdempotent R e → AxisIdempotent R f →
        Omega.And
          (Omega.And (AxisIdempotent R (fun i => R.mul (e i) (f i)))
            (Omega.And (AxisIdempotent R (fun i => R.join (e i) (f i)))
              (AxisIdempotent R (fun i => R.sub R.one (e i)))))
          (Omega.And
            (Same R (through R c (fun i => R.mul (e i) (f i)))
              (comp R (through R c e) (through R c f)))
            (Omega.And
              (Same R (through R c (fun i => R.sub R.one (e i)))
                ⟨fun i => R.sub R.one (e i), fun i => R.mul (e i) (c i)⟩)
              (Omega.And
                (Omega.Iff (∀ i, R.eqv (R.mul (e i) (f i)) (e i))
                  (∀ x, InRange R (through R c e) x → InRange R (through R c f) x))
                (Omega.And
                  (∀ x, Omega.Iff (InRange R (through R c (fun i => R.mul (e i) (f i))) x)
                    (Omega.And (InRange R (through R c e) x) (InRange R (through R c f) x)))
                  (∀ z, Omega.Iff (InRange R (through R c (fun i => R.join (e i) (f i))) z)
                    (Omega.Exists fun x : ι → A => Omega.Exists fun y : ι → A =>
                      Omega.And (InRange R (through R c e) x)
                        (Omega.And (InRange R (through R c f) y)
                          (SamePoint R z
                            (fun i => R.sub (R.add (x i) (y i)) (c i))))))))))) :=
  AxisAffine.through_boolean law central c

end D5.S3.Algebra.AxisAffineMaps.MapsThroughPoint
