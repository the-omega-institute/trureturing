/- GID: D5/S3/Analysis/IntervalIntegral/ExponentialSineCosine
   generality: G
   mirror-B: D5/B/S3/Analysis/IntervalIntegral/ExponentialSineCosine
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The exponential function, the sine and the cosine as interval maps with a computed rate, their addition formulas, derivatives and integrals. -/

module
prelude
public import OmegaMath.Calculus.Functions.Exponential.Properties
public import OmegaMath.Calculus.Functions.IntervalArguments

/-! The exponential function, the sine and the cosine on rational intervals.

For a sequence `s` of rational numbers of absolute value at most one, `dividedExtension h D` is the
function with the power series `Σ s k x ^ k / k!` on the rational interval `D`. It is a sequence of
monotone interval maps, each with values inside those of the preceding one, with a computed rate.
`exp D` has `s k = 1`, and `cos D` and `sin D` have the signs of the two trigonometric series.

Functions with values at rational points that may be irrational are compared by overlap of the
interval values at every level. `F.Primitive G D` says that for rational `x ≤ y` in `D` the
difference `G(y) - G(x)` overlaps `(y - x) F([x, y])` at every level. `F.integral a b` is the
integral between rational points, and `F.integralBetween x y` the one between sequences of
intervals, where an endpoint outside `D` is first moved to the nearest point of `D`.

The theorems apply proofs from `Omega.PowerSeries` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Analysis.IntervalIntegral.ExponentialSineCosine

open Omega Omega.Integral Omega.PowerSeries
open Omega.FiniteRatio (Le Lt zero one)
open Omega.RatioInterval (Inside Mem Ordered point)
open Omega.RatioInterval.Sequence (Convergent IsDyadic)

/-- The interval values belong to the power series. Let `|s k| ≤ 1` for all `k`. Every partial sum
of `Σ s k x ^ k / k!` of order at least `n` at a rational point `x` of an ordered interval `I`
inside `D` lies in the value of order `n` at `I`. With `s k = 1` and with the signs of the cosine
and of the sine these are the functions `exp D`, `cos D` and `sin D`. -/
theorem partial_sums_in_values {s : Omega.Nat → FiniteRatio} (bounded : Bounded s)
    {D I : RatioInterval} (oI : Ordered I) (hD : Inside I D) {x : FiniteRatio} (hx : Mem x I)
    {n m : Omega.Nat} (le : Omega.Nat.le n m) :
    Mem (partialSum (divided s) m x) (((dividedExtension bounded D).map n).toFun I) :=
  partialSum_mem_dividedExtension bounded oI hD hx le

/-- The exponential function of a sum. If the interval `K` overlaps `I + J`, the value at `K`
overlaps the product of the values at `I` and at `J` at every level, whatever the three domains are.
At rational points `x` and `y` the product is a convergent sequence, so that
`exp(x + y) = exp(x) exp(y)`. -/
theorem exponential_addition {D E F : RatioInterval} :
    Omega.And
      (∀ {I J K : RatioInterval}, Ordered I → Ordered J → Ordered K → Inside I D → Inside J E →
        Inside K F → RatioInterval.Overlap K (I.add J) → ∀ n,
          RatioInterval.Overlap (((exp F).map n).toFun K)
            ((((exp D).map n).toFun I).mul (((exp E).map n).toFun J)))
      (∀ {x y : FiniteRatio}, Inside (point x) D → Inside (point y) E →
        Convergent (RatioInterval.Sequence.mul ((exp D).value x) ((exp E).value y))) :=
  Omega.And.intro (fun oI oJ oK i j k h n => exp_add_of_overlap oI oJ oK i j k h n)
    (fun hx hy => convergent_exp_mul hx hy)

/-- The addition formulas and the sum of the squares. If the interval `K` overlaps `I + J`, the
value of the cosine at `K` overlaps `cos(I) cos(J) - sin(I) sin(J)` and that of the sine overlaps
`sin(I) cos(J) + cos(I) sin(J)`. If `I` and `J` overlap, `cos(I)² + sin(J)²` contains one. All this
holds at every level and whatever the domains are. At rational points the right sides of the two
formulas and the sum of the squares are convergent sequences, so these are equalities of numbers. -/
theorem trigonometric_identities {D E F : RatioInterval} :
    Omega.And
      (∀ {I J : RatioInterval}, Ordered I → Ordered J → Inside I D → Inside J E → ∀ n,
        Omega.And
          (∀ {K : RatioInterval}, Ordered K → Inside K F → RatioInterval.Overlap K (I.add J) →
            Omega.And
              (RatioInterval.Overlap (((cos F).map n).toFun K)
                (((((cos D).map n).toFun I).mul (((cos E).map n).toFun J)).add
                  ((((sin D).map n).toFun I).mul (((sin E).map n).toFun J)).neg))
              (RatioInterval.Overlap (((sin F).map n).toFun K)
                (((((sin D).map n).toFun I).mul (((cos E).map n).toFun J)).add
                  ((((cos D).map n).toFun I).mul (((sin E).map n).toFun J)))))
          (RatioInterval.Overlap I J → RatioInterval.Overlap (point one)
            (((((cos D).map n).toFun I).mul (((cos D).map n).toFun I)).add
              ((((sin E).map n).toFun J).mul (((sin E).map n).toFun J)))))
      (Omega.And
        (∀ {x y : FiniteRatio}, Inside (point x) D → Inside (point y) E →
          Omega.And
            (Convergent (RatioInterval.Sequence.add
              (RatioInterval.Sequence.mul ((cos D).value x) ((cos E).value y))
              (RatioInterval.Sequence.neg
                (RatioInterval.Sequence.mul ((sin D).value x) ((sin E).value y)))))
            (Convergent (RatioInterval.Sequence.add
              (RatioInterval.Sequence.mul ((sin D).value x) ((cos E).value y))
              (RatioInterval.Sequence.mul ((cos D).value x) ((sin E).value y)))))
        (∀ {x : FiniteRatio}, Inside (point x) D → Inside (point x) E →
          Convergent (RatioInterval.Sequence.add
            (RatioInterval.Sequence.mul ((cos D).value x) ((cos D).value x))
            (RatioInterval.Sequence.mul ((sin E).value x) ((sin E).value x))))) :=
  Omega.And.intro
    (fun oI oJ i j n => Omega.And.intro
      (fun oK k h => Omega.And.intro (cos_add_of_overlap oI oJ oK i j k h n)
        (sin_add_of_overlap oI oJ oK i j k h n))
      (fun h => cos_sin_square_of_overlap oI oJ i j h n))
    (Omega.And.intro
      (fun hx hy => Omega.And.intro (convergent_cos_formula hx hy) (convergent_sin_formula hx hy))
      (fun hx hy => convergent_cos_sin_square hx hy))

/-- The exponential function is positive. For every rational `x` in `D` the computed rational number
`expFloor x` is positive, and from the computed level `expLevel D x` on it is at most the lower end
of every interval for `exp(x)`. -/
theorem exponential_positive {D : RatioInterval} {x : FiniteRatio} (hx : Inside (point x) D) :
    Omega.And (Lt zero (expFloor x)) (∀ n, Omega.Nat.le (expLevel D x) n →
      Le (expFloor x) ((exp D).value x n).lower) :=
  exp_pos hx

/-- The exponential function is its own derivative. It is a primitive of itself, its integral from
`a` to `b` overlaps `exp(b) - exp(a)` for rational `a ≤ b` in `D`, and its integral from `x` to `y`
overlaps `exp(y) - exp(x)` for endpoints given by ordered nested sequences of intervals of width at
most `2^-k`, in whichever order the two numbers lie. -/
theorem exponential_integral {D : RatioInterval} :
    Omega.And ((exp D).Primitive (exp D).value D)
      (Omega.And
        (∀ {a b : FiniteRatio}, Le a b → Inside ⟨a, b⟩ D →
          RatioInterval.Sequence.Overlap ((exp D).integral a b) ((exp D).difference b a))
        (Ordered D → ∀ {x y : Omega.Nat → RatioInterval}, IsDyadic x → IsDyadic y →
          RatioInterval.Sequence.Overlap ((exp D).integralBetween x y)
            ((exp D).differenceBetween y x))) :=
  Omega.And.intro (primitive_exp D D)
    (Omega.And.intro (fun hab h => integral_exp hab h)
      (fun oD _ _ cx cy => integralBetween_exp oD cx cy))

/-- The sine is a primitive of the cosine, and minus the cosine is a primitive of the sine. For
rational `a ≤ b` in `D` the integrals from `a` to `b` overlap `sin(b) - sin(a)` and
`cos(a) - cos(b)`. The same holds for endpoints given by ordered nested sequences of intervals of
width at most `2^-k`, in whichever order the two numbers lie. -/
theorem sine_cosine_integrals {D : RatioInterval} :
    Omega.And
      (Omega.And ((cos D).Primitive (sin D).value D) ((sin D).Primitive (cos D).neg.value D))
      (Omega.And
        (∀ {a b : FiniteRatio}, Le a b → Inside ⟨a, b⟩ D →
          Omega.And
            (RatioInterval.Sequence.Overlap ((cos D).integral a b) ((sin D).difference b a))
            (RatioInterval.Sequence.Overlap ((sin D).integral a b) ((cos D).difference a b)))
        (Ordered D → ∀ {x y : Omega.Nat → RatioInterval}, IsDyadic x → IsDyadic y →
          Omega.And
            (RatioInterval.Sequence.Overlap ((cos D).integralBetween x y)
              ((sin D).differenceBetween y x))
            (RatioInterval.Sequence.Overlap ((sin D).integralBetween x y)
              ((cos D).differenceBetween x y)))) :=
  Omega.And.intro (Omega.And.intro (primitive_sin D D) (primitive_neg_cos D D))
    (Omega.And.intro (fun hab h => Omega.And.intro (integral_cos hab h) (integral_sin hab h))
      (fun oD _ _ cx cy => Omega.And.intro (integralBetween_cos oD cx cy)
        (integralBetween_sin oD cx cy)))

end D5.S3.Analysis.IntervalIntegral.ExponentialSineCosine
