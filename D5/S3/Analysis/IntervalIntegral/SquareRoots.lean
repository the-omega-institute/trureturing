/- GID: D5/S3/Analysis/IntervalIntegral/SquareRoots
   generality: G
   mirror-B: D5/B/S3/Analysis/IntervalIntegral/SquareRoots
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The square root on nonnegative rational intervals as interval maps with a computed rate, its characterization by the square and the sign, its integral, which rational numbers have a rational square root, and when interval extensions reach it. -/

module
prelude
public import OmegaMath.Calculus.Functions.IntervalArguments
public import OmegaMath.Calculus.Functions.SquareRootExtension
public import OmegaMath.Calculus.Integral.Stream.Rational

/-! The square root on rational intervals of nonnegative numbers.

`sqrt D h` is the square root on the interval `D`, whose lower end is at least zero by `h`. It is a
sequence of monotone interval maps, each with values inside those of the preceding one, with a
computed rate. `(sqrt D h).along x` is the sequence of its values at the sequence of intervals `x`.
`sqrtPrimitive D h` is the function `(2 / 3) x √x`. `F.Primitive G E` says that for rational `x ≤ y`
in `E` the difference `G(y) - G(x)` overlaps `(y - x) F([x, y])` at every level.

Values are compared by overlap at every level. An interval extension `G : Extension D` is a single
monotone interval map with a rate, and it has one rational value at every rational point.

`natDiv m n` is the quotient `m / n` of two natural numbers.

The theorems apply proofs from `Omega.SquareRoot`, `Omega.Arithmetic` and `Omega.Integral` of
OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Analysis.IntervalIntegral.SquareRoots

open Omega Omega.Integral Omega.SquareRoot
open Omega.FiniteRatio (Le Lt Equivalent zero natDiv)
open Omega.RatioInterval (Inside Ordered point)
open Omega.RatioInterval.Sequence (Convergent IsDyadic)

/-- The square root is determined by its square and its sign. Let `x` be a convergent sequence of
intervals inside `D`. A convergent sequence of intervals `J` overlaps the value at `x` exactly when
its square overlaps `x` and no interval of `J` lies entirely below zero. -/
theorem square_root_iff {D : RatioInterval} (h : Le zero D.lower)
    {x J : Omega.Nat → RatioInterval} (cx : Convergent x) (hx : ∀ n, Inside (x n) D)
    (cJ : Convergent J) :
    Omega.Iff (RatioInterval.Sequence.Overlap J ((sqrt D h).along x))
      (Omega.And (RatioInterval.Sequence.Overlap (RatioInterval.Sequence.mul J J) x)
        (∀ n, Le zero (J n).upper)) :=
  overlap_sqrt_iff h cx hx cJ

/-- The integral of the square root. The function `(2 / 3) x √x` is a primitive of the square root
on `D`. The integral of the square root from `a` to `b` overlaps the difference of the values of
this function for rational `a ≤ b` in `D`, and also for endpoints given by ordered nested sequences
of intervals of width at most `2^-k`, in whichever order the two numbers lie, where an endpoint
outside `D` is first moved to the nearest point of `D`. -/
theorem square_root_integral {D : RatioInterval} (h : Le zero D.lower) :
    Omega.And ((sqrt D h).Primitive (sqrtPrimitive D h).value D)
      (Omega.And
        (∀ {a b : FiniteRatio}, Le a b → Inside ⟨a, b⟩ D →
          RatioInterval.Sequence.Overlap ((sqrt D h).integral a b)
            ((sqrtPrimitive D h).difference b a))
        (Ordered D → ∀ {x y : Omega.Nat → RatioInterval}, IsDyadic x → IsDyadic y →
          RatioInterval.Sequence.Overlap ((sqrt D h).integralBetween x y)
            ((sqrtPrimitive D h).differenceBetween y x))) :=
  Omega.And.intro (primitive_sqrt D h)
    (Omega.And.intro (fun hab g => integral_sqrt h hab g)
      (fun oD _ _ cx cy => integralBetween_sqrt h oD cx cy))

/-- Which quotients of natural numbers have a rational square root. For `n > 0` the quotient `m / n`
is the square of a rational number exactly when the product `m n` is the square of a natural
number. -/
theorem quotient_is_rational_square_iff {m n : Omega.Nat} (hn : Omega.Nat.lt Omega.Nat.zero n) :
    Omega.Iff (Omega.Exists (fun s : FiniteRatio => Equivalent (s.mul s) (natDiv m n)))
      (Omega.Exists (fun q : Omega.Nat => Omega.Eq (q.mul q) (m.mul n))) :=
  Arithmetic.natDiv_square_iff hn

/-- Numbers without a rational square root. Between two rational numbers `a < b` there is a rational
number `x` that is not the square of a rational number. At this `x` no interval extension, on any
interval that contains `x`, has a value whose square overlaps `x`. -/
theorem exists_rational_without_square_root {a b : FiniteRatio} (h : Lt a b) :
    Omega.Exists (fun x : FiniteRatio => Omega.And (Omega.And (Lt a x) (Lt x b))
      (Omega.And (∀ s : FiniteRatio, Omega.Not (Equivalent (s.mul s) x))
        (∀ {D : RatioInterval}, Inside (point x) D → ∀ F : Extension D,
          Omega.Not (RatioInterval.Overlap
            ((F.map.toFun (point x)).mul (F.map.toFun (point x))) (point x))))) :=
  (Arithmetic.exists_not_rational_square h).elim (fun x hx =>
    Omega.Exists.intro x (Omega.And.intro hx.left (Omega.And.intro hx.right (fun inD F o =>
      have value := F.same_point inD
      have meet := RatioInterval.overlap_congr
        (RatioInterval.same_trans (RatioInterval.mul_congr value value) (point_mul_point _ _))
        (RatioInterval.same_refl _) o
      hx.right _ (FiniteRatio.le_antisymm meet.left meet.right)))))

/-- When an interval extension has the values of the square root. On an interval `D` of nonnegative
numbers with its endpoints in order this is the case exactly when `D` is a single point and this
point is the square of a rational number. So no interval extension on an interval of positive length
has the values of the square root at the rational points. -/
theorem square_root_has_interval_extension_iff {D : RatioInterval} (h : Le zero D.lower)
    (oD : Ordered D) :
    Omega.Iff
      (Omega.Exists (fun G : Extension D => ∀ x, Inside (point x) D →
        RatioInterval.Sequence.Overlap ((sqrt D h).value x)
          ((StreamExtension.ofExtension G).value x)))
      (Omega.And (Equivalent D.lower D.upper)
        (Omega.Exists (fun r : FiniteRatio => Equivalent (r.mul r) D.lower))) :=
  sqrt_extension_iff h oD

end D5.S3.Analysis.IntervalIntegral.SquareRoots
