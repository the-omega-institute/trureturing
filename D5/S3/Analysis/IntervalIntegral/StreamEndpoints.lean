/- GID: D5/S3/Analysis/IntervalIntegral/StreamEndpoints
   generality: G
   mirror-B: D5/B/S3/Analysis/IntervalIntegral/StreamEndpoints
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Integrals between endpoints that are given by streams of rational intervals, the indefinite integral, and the two directions of the fundamental theorem. -/

module
prelude
public import OmegaMath.Calculus.Integral.Stream.BetweenLinear

/-! Integrals between endpoints that may be irrational.

A stream extension `F` on an interval `D` with rational endpoints is a sequence of monotone interval
maps on `D`, each with values inside those of the preceding one, with the rate `F.precision`,
`F.stage`. Its values at rational points are sequences of rational intervals that shrink to one
number, which may be irrational.

`F.Primitive G E` says that for rational `x ≤ y` in `E` the difference `G(y) - G(x)` overlaps
`(y - x) F([x, y])` at every level. `F.indefinite` is the integral from the lower end of `D` as a
stream extension on `D`. `F.integralBetween x y` is the integral from `x` to `y`, where both
endpoints are sequences of intervals: the difference of the values of `F.indefinite` at `y` and at
`x`, read at computed levels. An endpoint outside `D` is first moved to the nearest point of `D`.

`IsDyadic I` says that the intervals `I k` are ordered, nested and at most `2^-k` wide. Sequences
are compared by overlap at every level, which for such sequences means equality of the numbers.

The theorems apply proofs from `Omega.Integral.StreamExtension` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Analysis.IntervalIntegral.StreamEndpoints

open Omega Omega.Integral
open Omega.FiniteRatio (Le Lt zero)
open Omega.RatioInterval (Inside Ordered point)
open Omega.RatioInterval.Sequence (Convergent IsDyadic const sample shift)

/-- The fundamental theorem for rational endpoints. Let `G` assign a convergent sequence of
intervals to every rational point of `E`, an interval inside `D`. Then `G` is a primitive of `F` on
`E` exactly when for all rational `x ≤ y` in `E` the integral of `F` from `x` to `y` overlaps
`G(y) - G(x)`. -/
theorem primitive_iff_integral_differences {D : RatioInterval} (F : StreamExtension D)
    {G : FiniteRatio → Omega.Nat → RatioInterval} {E : RatioInterval} (hE : Inside E D)
    (c : ∀ x, Inside (point x) E → Convergent (G x)) :
    Omega.Iff (F.Primitive G E)
      (∀ x y, Le x y → Inside ⟨x, y⟩ E → RatioInterval.Sequence.Overlap (F.enclosure x y)
        (RatioInterval.Sequence.add (G y) (RatioInterval.Sequence.neg (G x)))) :=
  F.primitive_iff hE c

/-- Two primitives of the same function differ by a constant. Let `G` and `H` assign convergent
sequences of intervals to the rational points of `E`, an interval inside `D`, and let both be
primitives of `F` on `E`. Then `G(q) - H(q)` overlaps `G(p) - H(p)` for all rational points `p` and
`q` of `E`. -/
theorem primitives_differ_by_constant {D : RatioInterval} (F : StreamExtension D)
    {G H : FiniteRatio → Omega.Nat → RatioInterval} {E : RatioInterval} (hE : Inside E D)
    (cG : ∀ x, Inside (point x) E → Convergent (G x))
    (cH : ∀ x, Inside (point x) E → Convergent (H x))
    (hG : F.Primitive G E) (hH : F.Primitive H E) {p q : FiniteRatio} (hp : Inside (point p) E)
    (hq : Inside (point q) E) :
    RatioInterval.Sequence.Overlap
      (RatioInterval.Sequence.add (G q) (RatioInterval.Sequence.neg (H q)))
      (RatioInterval.Sequence.add (G p) (RatioInterval.Sequence.neg (H p))) :=
  let R := F.restrict hE
  have move {a b c d : FiniteRatio} (h : Le (a.sub b) (c.sub d)) : Le (a.sub c) (b.sub d) :=
    FiniteRatio.sub_le_iff_le_add.mpr (FiniteRatio.le_trans (FiniteRatio.sub_le_iff_le_add.mp h)
      (FiniteRatio.le_of_equivalent (FiniteRatio.equivalent_trans
        (FiniteRatio.equivalent_symm (rationalRingLaws.add_assoc b c d.neg))
        (FiniteRatio.equivalent_trans
          (FiniteRatio.add_congr (rationalRingLaws.add_comm b c) (FiniteRatio.equivalent_refl _))
          (rationalRingLaws.add_assoc c b d.neg)))))
  have swap {a b c d : FiniteRatio} (h : Le (a.sub b) (c.sub d)) : Le (d.sub b) (c.sub a) :=
    FiniteRatio.le_congr (FiniteRatio.neg_sub b d) (FiniteRatio.neg_sub a c)
      (FiniteRatio.neg_le_neg (move h))
  have same := RatioInterval.Sequence.overlap_trans_of_convergent
    ((cG q hq).add (cG p hp).neg).nested
    ((R.indefinite.convergent_value hq).add (R.indefinite.convergent_value hp).neg)
    ((cH q hq).add (cH p hp).neg).nested
    (RatioInterval.Sequence.overlap_symm (R.overlap_indefinite_primitive cG hG hp hq))
    (R.overlap_indefinite_primitive cH hH hp hq)
  fun n => Omega.And.intro (move (same n).left) (swap (same n).right)

/-- The indefinite integral of `F` from the lower end of `D`. Its value at a rational point `x` of
`D` overlaps the integral up to `x`, and it is a primitive of `F` on `D`. Its derivative is `F` with
the rate of `F`: if `|x - y| ≤ F.precision e`, then from `F.stage e` on the difference of its values
at `y` and `x` overlaps `y - x` times an interval of width at most `e` that contains the values of
`F` at `x` and at `y`. -/
theorem indefinite_integral {D : RatioInterval} (F : StreamExtension D) :
    Omega.And
      (∀ {x : FiniteRatio}, Inside (point x) D →
        RatioInterval.Sequence.Overlap (F.enclosure D.lower x) (F.indefinite.value x))
      (Omega.And (F.Primitive F.indefinite.value D)
        (∀ {e x y : FiniteRatio}, Lt zero e → Inside (point x) D → Inside (point y) D →
          Le (x.sub y).abs (F.precision e) → ∀ {n : Omega.Nat}, Omega.Nat.le (F.stage e) n →
            Omega.And
              (Omega.And (Le ((F.map n).toFun (span (point x) (point y))).width e)
                (Omega.And (Inside (F.value x n) ((F.map n).toFun (span (point x) (point y))))
                  (Inside (F.value y n) ((F.map n).toFun (span (point x) (point y))))))
              (RatioInterval.Overlap ((F.indefinite.value y n).add (F.indefinite.value x n).neg)
                ((point (y.sub x)).mul ((F.map n).toFun (span (point x) (point y))))))) :=
  Omega.And.intro (fun h => F.overlap_indefinite h)
    (Omega.And.intro F.primitive_indefinite
      (fun he hx hy d _ hn => F.derivative_indefinite he hx hy d hn))

/-- The integral between two streams is a stream. Let the endpoints of `D` be in order. The integral
between two ordered nested sequences with widths at most `2^-k` is again such a sequence, in
whichever order the two numbers lie. For rational `a ≤ b` in `D`, given by constant sequences, it
overlaps the integral defined by interval sums over `[a, b]`. -/
theorem integral_between_streams {D : RatioInterval} (F : StreamExtension D) (oD : Ordered D) :
    Omega.And
      (∀ {x y : Omega.Nat → RatioInterval}, IsDyadic x → IsDyadic y →
        IsDyadic (F.integralBetween x y))
      (∀ {a b : FiniteRatio}, Le a b → Inside ⟨a, b⟩ D →
        RatioInterval.Sequence.Overlap (F.integralBetween (const a) (const b))
          (F.integral a b)) :=
  Omega.And.intro (fun cx cy => F.isDyadic_integralBetween oD cx cy)
    (fun hab hD => F.overlap_integralBetween_const hab hD)

/-- The integral between streams depends only on the numbers. If the values of `F` and `G` overlap
at the rational points of `D`, `x` overlaps `x'` and `y` overlaps `y'`, then the integral of `F`
from `x` to `y` overlaps that of `G` from `x'` to `y'`. -/
theorem between_streams_depends_on_numbers {D : RatioInterval} (F G : StreamExtension D)
    (oD : Ordered D)
    (h : ∀ p, Inside (point p) D → RatioInterval.Sequence.Overlap (F.value p) (G.value p))
    {x x' y y' : Omega.Nat → RatioInterval} (cx : IsDyadic x) (cx' : IsDyadic x')
    (cy : IsDyadic y) (cy' : IsDyadic y') (ex : RatioInterval.Sequence.Overlap x x')
    (ey : RatioInterval.Sequence.Overlap y y') :
    RatioInterval.Sequence.Overlap (F.integralBetween x y) (G.integralBetween x' y') :=
  StreamExtension.overlap_between F G oD h cx cx' cy cy' ex ey

/-- Additivity for endpoints in any order. The integral from `x` to `z` overlaps the sum of the
integrals from `x` to `y` and from `y` to `z`, both read one level later, and this sum is again
ordered, nested and at most `2^-k` wide. Exchanging the endpoints changes the sign of every interval
of the integral. -/
theorem between_streams_additive {D : RatioInterval} (F : StreamExtension D) (oD : Ordered D)
    {x y z : Omega.Nat → RatioInterval} (cx : IsDyadic x) (cy : IsDyadic y) (cz : IsDyadic z) :
    Omega.And
      (Omega.And
        (IsDyadic (RatioInterval.Sequence.add
          (sample (shift Omega.Nat.one) (F.integralBetween x y))
          (sample (shift Omega.Nat.one) (F.integralBetween y z))))
        (RatioInterval.Sequence.Overlap (F.integralBetween x z)
          (RatioInterval.Sequence.add (sample (shift Omega.Nat.one) (F.integralBetween x y))
            (sample (shift Omega.Nat.one) (F.integralBetween y z)))))
      (RatioInterval.Sequence.Same (F.integralBetween y x)
        (RatioInterval.Sequence.neg (F.integralBetween x y))) :=
  Omega.And.intro (F.integralBetween_add oD cx cy cz) (F.integralBetween_swap x y)

/-- The integral between streams is linear up to overlap. The integral of `F + G` from `x` to `y`
overlaps the sum of the integrals, both read one level later, and the integral of `c F` overlaps
the multiple of the integral by `c`, for every rational `c`. -/
theorem between_streams_linear {D : RatioInterval} (F G : StreamExtension D) (oD : Ordered D)
    {x y : Omega.Nat → RatioInterval} (cx : IsDyadic x) (cy : IsDyadic y) :
    Omega.And
      (Omega.And
        (IsDyadic (RatioInterval.Sequence.add
          (sample (shift Omega.Nat.one) (F.integralBetween x y))
          (sample (shift Omega.Nat.one) (G.integralBetween x y))))
        (RatioInterval.Sequence.Overlap ((F.add G).integralBetween x y)
          (RatioInterval.Sequence.add (sample (shift Omega.Nat.one) (F.integralBetween x y))
            (sample (shift Omega.Nat.one) (G.integralBetween x y)))))
      (∀ c : FiniteRatio, RatioInterval.Sequence.Overlap ((F.smul c).integralBetween x y)
        (RatioInterval.Sequence.mul (const c) (F.integralBetween x y))) :=
  Omega.And.intro (StreamExtension.integralBetween_sum F G oD cx cy)
    (fun c => F.integralBetween_smul c oD cx cy)

/-- The fundamental theorem for endpoints given by streams. Let the values of `G` be a primitive of
`F` on `D`. Then the integral of `F` from `x` to `y` overlaps the difference of the values of `G` at
`y` and at `x`, where an endpoint outside `D` is first moved to the nearest point of `D`. This
difference is ordered, nested and at most `2^-k` wide. -/
theorem between_streams_primitive {D : RatioInterval} (F G : StreamExtension D) (oD : Ordered D)
    (h : F.Primitive G.value D) {x y : Omega.Nat → RatioInterval} (cx : IsDyadic x)
    (cy : IsDyadic y) :
    Omega.And (IsDyadic (G.differenceBetween y x))
      (RatioInterval.Sequence.Overlap (F.integralBetween x y) (G.differenceBetween y x)) :=
  StreamExtension.integralBetween_primitive F G oD h cx cy

end D5.S3.Analysis.IntervalIntegral.StreamEndpoints
