/- GID: D5/S3/Algebra/AxisAffineMaps/ImagesAndFlats
   generality: G
   mirror-B: D5/B/S3/Algebra/AxisAffineMaps/ImagesAndFlats
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Images of axiswise affine maps over an arbitrary ring, namely membership and inclusion for idempotent maps, the exact condition for a bijection with the coordinate flats, and the maps whose image is the image of an idempotent map. -/

module
prelude
public import OmegaMath.Algebra.Ring.AxisAffine.Flats
public import OmegaMath.Algebra.Ring.AxisAffine.Regular
public import OmegaMath.Data.Finite.Search

/-! Images of the maps `x ↦ a x + b` computed on each axis separately.

The coefficients lie in a ring whose product need not commute, given by its operations `R` and a
relation `R.eqv` that plays the part of equality. `ι` is any type of axes, finite or not. The
product of maps is `(a, b) ⋆ (c, d) = (a c, a d + b)`, and a map is idempotent when `P ⋆ P = P`.
`InRange R P x` says that `x` is a value of `P`, and `SameRange R P Q` that `P` and `Q` have the
same values.

A coordinate flat is the set of all points with prescribed values on some of the axes. The
prescribed axes are given by a function `J : ι → Bool`. `RangeBijOnFlats R ι` says that the image of
every idempotent map is a flat, that idempotent maps with the same image are the same, and that
every flat is the image of an idempotent map. `Splits R a J` says that `a i` is zero where `J i` is
true and one where `J i` is false.

`AxisChoice ι B` says that a choice of an element of `B` for every axis can be made on all axes at
once. `HasNumbering (@Omega.Eq ι) n` says that the axes can be numbered by the numbers below `n`.

The theorems apply proofs from `Omega.AxisAffine` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Algebra.AxisAffineMaps.ImagesAndFlats

open Omega
open Omega.AxisAffine (act comp Same SamePoint Idempotent InRange SameRange Splits
  RangeBijOnFlats)
open Omega.FiniteCount (HasNumbering)

universe u v

variable {ι : Type v} {A : Type u} {relation : A → A → Prop} {R : RingOps A relation}

/-- Let `Q` be an idempotent map. A point is a value of `Q` exactly when `Q` leaves it fixed. For an
arbitrary map `P`, every value of `P` is a value of `Q` exactly when `Q ⋆ P = P`. -/
theorem image_of_idempotent (law : R.Laws) {Q : AxisAffine ι A} (idempotent : Idempotent R Q) :
    Omega.And
      (∀ x : ι → A, Omega.Iff (InRange R Q x) (SamePoint R (act R Q x) x))
      (∀ P : AxisAffine ι A,
        Omega.Iff (∀ x, InRange R P x → InRange R Q x) (Same R (comp R Q P) P)) :=
  Omega.And.intro (AxisAffine.mem_range_act_iff law idempotent)
    (fun P => AxisAffine.range_subset_iff law P idempotent)

/-- Taking the image is a bijection from the idempotent maps to the coordinate flats exactly when
every family of idempotent elements, one on each axis, splits into zeros and ones by a function from
the axes to the Booleans. Nothing is assumed about the ring or the axes. -/
theorem image_bijection_iff_splitting (law : R.Laws) :
    Omega.Iff (RangeBijOnFlats R ι)
      (∀ a : ι → A, (∀ i, R.IsIdempotent (a i)) → Omega.Exists (Splits R a)) :=
  AxisAffine.range_bijOn_axis_flats_iff_marked law

/-- Let there be at least one axis. Taking the image is a bijection from the idempotent maps to the
coordinate flats exactly when zero and one are the only idempotent elements of the ring. This holds
for any type of axes if a Boolean function tests which ring elements are zero, and for any ring if
there are finitely many axes. -/
theorem image_bijection_iff (law : R.Laws) (axis : Omega.Nonempty ι) :
    Omega.And
      (∀ test : A → Omega.Bool,
        (∀ a, Omega.Iff (Omega.Eq (test a) Omega.Bool.true) (R.eqv a R.zero)) →
          Omega.Iff (RangeBijOnFlats R ι) R.OnlyTrivialIdempotents)
      (∀ n : Omega.Nat, HasNumbering (@Omega.Eq ι) n →
        Omega.Iff (RangeBijOnFlats R ι) R.OnlyTrivialIdempotents) :=
  Omega.And.intro
    (fun test correct => AxisAffine.range_bijOn_axis_flats_iff law axis
      (AxisAffine.zeroOneMarked_of_test test correct ι))
    (fun _ numbered => AxisAffine.range_bijOn_axis_flats_iff law axis
      (AxisAffine.zeroOneMarked_of_axisChoice (numbered.axisChoice Omega.Bool)))

/-- Let `P` be an arbitrary map with multipliers `a`. Some idempotent map has the same image as `P`
exactly when there is a family `x` with `a i x i a i = a i` on every axis. If an element of the ring
can be chosen on all axes at once, it is enough to find such an element on each axis separately. For
finitely many axes such choices can be made. -/
theorem idempotent_with_same_image_iff (law : R.Laws) (P : AxisAffine ι A) :
    Omega.And
      (Omega.Iff
        (Omega.Exists fun E : AxisAffine ι A => Omega.And (Idempotent R E) (SameRange R E P))
        (Omega.Exists fun x : ι → A =>
          ∀ i, R.eqv (R.mul (R.mul (P.mult i) (x i)) (P.mult i)) (P.mult i)))
      (Omega.And
        (AxisChoice ι A →
          Omega.Iff
            (Omega.Exists fun E : AxisAffine ι A => Omega.And (Idempotent R E) (SameRange R E P))
            (∀ i, Omega.Exists fun x : A =>
              R.eqv (R.mul (R.mul (P.mult i) x) (P.mult i)) (P.mult i)))
        (∀ n : Omega.Nat, HasNumbering (@Omega.Eq ι) n → AxisChoice ι A)) :=
  Omega.And.intro (AxisAffine.exists_idempotent_range_iff law P)
    (Omega.And.intro (fun choice => AxisAffine.exists_idempotent_range_iff_axiswise law choice P)
      (fun _ numbered => numbered.axisChoice A))

end D5.S3.Algebra.AxisAffineMaps.ImagesAndFlats
