/- GID: D5/S3/Algebra/AxisAffineMaps/IdempotentCriterion
   generality: G
   mirror-B: D5/B/S3/Algebra/AxisAffineMaps/IdempotentCriterion
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Composition of axiswise affine maps over an arbitrary ring, the criterion for such a map to equal its own square, and the rings over which these maps only keep or pin axes. -/

module
prelude
public import OmegaMath.Algebra.Ring.AxisAffine.Basic

/-! Maps `x ↦ a x + b` computed on each axis separately.

The coefficients lie in a ring whose product need not commute. The ring is given by its operations
`R` and a relation `R.eqv` that plays the part of equality. `ι` is any type of axes, finite or not.
A map `P` has a multiplier `P.mult i` and a shift `P.shift i` on every axis `i`. Two maps are the
same when their multipliers and their shifts agree on every axis, and two points are the same when
their coordinates agree on every axis. The product is `(a, b) ⋆ (c, d) = (a c, a d + b)`, computed
on each axis. A map is idempotent when `P ⋆ P = P`.

The theorems apply proofs from `Omega.AxisAffine` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Algebra.AxisAffineMaps.IdempotentCriterion

open Omega
open Omega.AxisAffine (act comp Same SamePoint Idempotent)

universe u v

variable {ι : Type v} {A : Type u} {relation : A → A → Prop} {R : RingOps A relation}

/-- The product of two maps acts as the composite of their actions, with the right map applied
first. The product is associative. Two maps are the same exactly when they act in the same way on
every point. -/
theorem composition_of_actions (law : R.Laws) :
    Omega.And
      (∀ (P Q : AxisAffine ι A) (x : ι → A),
        SamePoint R (act R (comp R P Q) x) (act R P (act R Q x)))
      (Omega.And
        (∀ P Q S : AxisAffine ι A,
          Same R (comp R (comp R P Q) S) (comp R P (comp R Q S)))
        (∀ P Q : AxisAffine ι A,
          Omega.Iff (Same R P Q) (∀ x, SamePoint R (act R P x) (act R Q x)))) :=
  Omega.And.intro (AxisAffine.act_comp law)
    (Omega.And.intro (AxisAffine.comp_assoc law) (AxisAffine.same_iff_act law))

/-- A map with multipliers `a` and shifts `b` is idempotent exactly when `a a = a` and `a b = 0` on
every axis. -/
theorem idempotent_iff (law : R.Laws) (P : AxisAffine ι A) :
    Omega.Iff (Idempotent R P)
      (∀ i, Omega.And (R.eqv (R.mul (P.mult i) (P.mult i)) (P.mult i))
        (R.eqv (R.mul (P.mult i) (P.shift i)) R.zero)) :=
  AxisAffine.idempotent_iff law P

/-- Let there be at least one axis. A map keeps an axis when its multiplier there is one and its
shift is zero, and it pins an axis when its multiplier there is zero. The idempotent maps are
exactly the maps that keep or pin every axis if and only if zero and one are the only idempotent
elements of the ring. -/
theorem keep_or_pin_iff (law : R.Laws) (axis : Omega.Nonempty ι) :
    Omega.Iff
      (∀ P : AxisAffine ι A, Omega.Iff (Idempotent R P)
        (∀ i, Omega.Or
          (Omega.And (R.eqv (P.mult i) R.one) (R.eqv (P.shift i) R.zero))
          (R.eqv (P.mult i) R.zero)))
      R.OnlyTrivialIdempotents :=
  AxisAffine.keep_or_pin_iff law axis

end D5.S3.Algebra.AxisAffineMaps.IdempotentCriterion
