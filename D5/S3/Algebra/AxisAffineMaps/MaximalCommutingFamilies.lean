/- GID: D5/S3/Algebra/AxisAffineMaps/MaximalCommutingFamilies
   generality: G
   mirror-B: D5/B/S3/Algebra/AxisAffineMaps/MaximalCommutingFamilies
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Over a ring with finitely many idempotents, sending a point to the idempotent axiswise affine maps that fix it is a bijection onto the located maximal commuting families exactly when these idempotents are central. -/

module
prelude
public import OmegaMath.Algebra.Ring.AxisAffine.Maximal

/-! Points and maximal families of commuting idempotent maps.

An axiswise affine map has a multiplier `a` and a shift `b` on every axis `i` of `ι` and sends `x`
to `a i * x i + b i` there. The scalars form a ring that need not be commutative, given by its
operations, its laws and the relation `R.eqv` by which elements are compared.
`AxisAffine.Fixing R c` is the family of the idempotent maps that fix the point `c`. A family of
idempotent maps that commute with each other is maximal when it contains every such family that
contains it.

A family is located when, for every axis and every idempotent scalar, some map in the family has
this scalar as its multiplier on this axis, or none has. With excluded middle every family is
located. `AxisChoice ι A` says that a point can be chosen from nonempty conditions on its single
coordinates, which holds for finitely many axes and, with the axiom of choice, for all types of
axes. `HasNumbering E n` says that the elements modulo `E` can be numbered by the indices below
`n`, so the type is finite with a Boolean equality test.

The theorems apply proofs from `Omega.AxisAffine` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Algebra.AxisAffineMaps.MaximalCommutingFamilies

open Omega Omega.FiniteCount

universe u v

variable {ι : Type v} {A : Type u} {relation : A → A → Prop} {R : RingOps A relation}

/-- Let the ring have finitely many idempotents, let there be at least one axis, and let points be
chosen axis by axis. The following are equivalent. Every idempotent scalar commutes with every
scalar. Sending a point to the idempotent maps that fix it is a bijection from the points to the
located maximal families of commuting idempotent maps: every such family of a point is maximal and
located, two points have the same family exactly when they are equal, and every located maximal
family is the family of a point. The ring and the type of axes may be infinite. -/
theorem located_maximal_families_iff (law : R.Laws) (axis : Omega.Nonempty ι)
    (choice : AxisChoice ι A) {m : Omega.Nat} (idempotents : HasCount R.eqv R.IsIdempotent m) :
    Omega.Iff
      (Omega.And (∀ c : ι → A, Omega.And
          (AxisAffine.MaximalCommuting R (AxisAffine.Fixing R c))
          (AxisAffine.Located R (AxisAffine.Fixing R c)))
        (Omega.And (∀ c d : ι → A, Omega.Iff
            (∀ P, Omega.Iff (AxisAffine.Fixing R c P) (AxisAffine.Fixing R d P))
            (AxisAffine.SamePoint R c d))
          (∀ C : AxisAffine ι A → Prop, AxisAffine.MaximalCommuting R C →
            AxisAffine.Located R C → Omega.Exists fun c : ι → A =>
              ∀ P, Omega.Iff (C P) (AxisAffine.Fixing R c P))))
      R.CentralIdempotents :=
  AxisAffine.maximal_commuting_bijOn_iff_of_located law axis choice idempotents

/-- Let the ring and the nonempty type of axes be finite with Boolean equality tests, and let
families be given by Boolean membership functions. Sending a point to the idempotent maps that fix
it is a bijection from the points to the maximal families of commuting idempotent maps if and only
if every idempotent scalar commutes with every scalar. -/
theorem boolean_maximal_families_iff (law : R.Laws) {n m : Omega.Nat}
    (axes : HasNumbering (Omega.Eq (α := ι)) n) (axis : Omega.Nonempty ι)
    (scalars : HasNumbering R.eqv m) :
    Omega.Iff
      (Omega.And (∀ c : ι → A, Omega.Exists fun C : AxisAffine ι A → Omega.Bool =>
          Omega.And (AxisAffine.MaximalBooleanCommuting R C)
            (∀ P, Omega.Iff (Omega.Eq (C P) Omega.Bool.true) (AxisAffine.Fixing R c P)))
        (Omega.And (∀ c d : ι → A, Omega.Iff
            (∀ P, Omega.Iff (AxisAffine.Fixing R c P) (AxisAffine.Fixing R d P))
            (AxisAffine.SamePoint R c d))
          (∀ C : AxisAffine ι A → Omega.Bool, AxisAffine.MaximalBooleanCommuting R C →
            Omega.Exists fun c : ι → A => ∀ P,
              Omega.Iff (Omega.Eq (C P) Omega.Bool.true) (AxisAffine.Fixing R c P))))
      R.CentralIdempotents :=
  AxisAffine.maximal_commuting_bijOn_iff law axes axis scalars

end D5.S3.Algebra.AxisAffineMaps.MaximalCommutingFamilies
