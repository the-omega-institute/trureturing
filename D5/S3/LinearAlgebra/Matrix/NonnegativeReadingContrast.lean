/- GID: D5/S3/LinearAlgebra/Matrix/NonnegativeReadingContrast
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/NonnegativeReadingContrast
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The exact range of the difference of two nonnegative entries in a normalized form on three points, and in a form on five points with two transported points. -/

module
prelude
public import OmegaMath.Algebra.OrderedRing.ThreeReadings
public import OmegaMath.Algebra.OrderedRing.TransportedRatio

/-! How far two nonnegative readings of one point can differ.

The form on three points has diagonal entries one, the entry `r` between the first two points and
the readings `a` and `b` between these points and the third one. The form on five points adds two
transported points. In the order `x, y, z, w, v` its matrix is

`1 t a b e / t 1 b c a / a b 1 t t / b c t 1 s / e a t s 1`.

`threePointForm` and `transportedForm` are the values of these forms at given weights, written out
as polynomials.

An ordered ring is given by its operations `o.ring`, a relation `o.ring.eqv` that plays the part of
equality, an order `o.le` and a Boolean test for the order. The integers and the exact finite
ratios, compared by value, are examples. `PositiveInverses o` says that every positive element has
an inverse, as in a linearly ordered field.

The theorems apply proofs from `Omega.OrderedRingOps` and `Omega.FiniteRatio` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.LinearAlgebra.Matrix.NonnegativeReadingContrast

open Omega
open Omega.OrderedRingOps (threePointForm transportedForm PositiveInverses TransportedReadings
  TransportedCap)
open Omega.FiniteRatio (Le Equivalent zero one oneHalf fiveQuarters)

/-- Three points. In a linearly ordered commutative ring two nonnegative readings `a` and `b` with
`a - b = d` that make `x² + y² + z² + 2 (r x y + a x z + b y z)` nonnegative for all `x`, `y`, `z`
exist exactly when `r² + d² ≤ 1`. The sign of `r` is arbitrary. -/
theorem three_point_contrast_iff {A : Type} {relation : A → A → Prop}
    {o : OrderedRingOps A relation} (law : o.Laws) (r d : A) :
    Omega.Iff
      (Omega.Exists fun a : A => Omega.Exists fun b : A =>
        Omega.And (o.le o.ring.zero a) (Omega.And (o.le o.ring.zero b)
          (Omega.And (o.ring.eqv (o.ring.sub a b) d)
            (∀ x y z : A, o.le o.ring.zero (threePointForm o.ring r a b x y z)))))
      (o.le (o.ring.add (o.ring.square r) (o.ring.square d)) o.ring.one) :=
  OrderedRingOps.exists_nonnegative_readings_iff law r d

/-- Five points over an ordered field. Let `t ≥ 0` and let every positive element have an inverse.
Nonnegative readings `a`, `b`, `c`, `e`, `s` with `a - b = d` that make the five-point form
nonnegative at all weights exist exactly when `q = d²` satisfies the bound with cleared
denominators: `q ≤ (1 - t²)²` if `2 t ≤ 1`, `16 q ≤ (5 - 4 t)²` if `2 t > 1` and
`(2 t - 1)² ≤ 4 (1 - t²)`, and `q ≤ (2 t - 1)² (1 - t²)` otherwise. For `t > 1` neither side
holds. -/
theorem five_point_contrast_iff_of_inverses {A : Type} {relation : A → A → Prop}
    {o : OrderedRingOps A relation} (law : o.Laws) (inverses : PositiveInverses o) (t d : A)
    (nonnegative : o.le o.ring.zero t) :
    Omega.Iff (TransportedReadings o t d) (TransportedCap o t (o.ring.square d)) :=
  OrderedRingOps.exists_transported_readings_iff_cap law inverses t d nonnegative

/-- Five points over the rational numbers. Let `t ≥ 0`. Nonnegative rational readings `a`, `b`, `c`,
`e`, `s` with `a - b = d` that make the five-point form nonnegative at all rational weights exist
exactly when `d² ≤ (1 - t²)²` for `t ≤ 1/2`, `d² ≤ (5/4 - t)²` for `t > 1/2` with
`(t - 1/2)² ≤ 1 - t²`, and `d² ≤ (2 t - 1)² (1 - t²)` for `t > 1/2` with `(t - 1/2)² > 1 - t²`.
The bound `t ≤ 1` is not assumed. For `t > 1` neither side holds. -/
theorem five_point_contrast_iff (t d : FiniteRatio) (nonnegative : Le zero t) :
    Omega.Iff
      (Omega.Exists fun a : FiniteRatio => Omega.Exists fun b : FiniteRatio =>
        Omega.Exists fun c : FiniteRatio => Omega.Exists fun e : FiniteRatio =>
          Omega.Exists fun s : FiniteRatio =>
            Omega.And
              (Omega.And (Omega.And (Le zero a) (Le zero b))
                (Omega.And (Le zero c) (Omega.And (Le zero e) (Le zero s))))
              (Omega.And (Equivalent (a.sub b) d)
                (∀ x y z w v : FiniteRatio,
                  Le zero (transportedForm rationalRing t a b c e s x y z w v))))
      (Omega.And (Le t oneHalf → Le d.square (one.sub t.square).square)
        (Omega.And
          (Omega.Not (Le t oneHalf) → Le (t.sub oneHalf).square (one.sub t.square) →
            Le d.square (fiveQuarters.sub t).square)
          (Omega.Not (Le t oneHalf) →
            Omega.Not (Le (t.sub oneHalf).square (one.sub t.square)) →
              Le d.square (((t.add t).sub one).square.mul (one.sub t.square))))) :=
  FiniteRatio.exists_transported_readings_iff t d nonnegative

end D5.S3.LinearAlgebra.Matrix.NonnegativeReadingContrast
