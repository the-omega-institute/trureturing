/- GID: D5/S3/LinearAlgebra/Matrix/OrderedRingBinaryForm
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/OrderedRingBinaryForm
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact criteria over any linearly ordered commutative ring for a binary quadratic form to be nonnegative everywhere, by the discriminant and by the coefficients. -/

module
prelude
public import OmegaMath.Algebra.OrderedRing.QuadraticDiscriminant

/-! The form `a x² + b x y + c y²` over a linearly ordered commutative ring.

An ordered ring is given by its operations `o.ring`, a relation `o.ring.eqv` that plays the part of
equality, an order `o.le` and a Boolean test for the order. `o.Laws` states the laws of a linearly
ordered commutative ring: the sum preserves bounds, the product of two positive elements is
positive, and zero is less than one. No division is used. The integers and the exact finite ratios,
compared by value, are examples.

`binaryForm r a b c x y` is `a x² + b x y + c y²`, and `discriminant r a b c` is `b² - 4 a c`. The
middle coefficient is `b`, not `2 b`.

The theorems apply proofs from `Omega.OrderedRingOps` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.LinearAlgebra.Matrix.OrderedRingBinaryForm

open Omega
open Omega.OrderedRingOps (binaryForm discriminant)

variable {A : Type} {relation : A → A → Prop} {o : OrderedRingOps A relation}

/-- Let `a > 0`. The form `a x² + b x y + c y²` is nonnegative for all `x` and `y` exactly when its
discriminant `b² - 4 a c` is at most zero. -/
theorem nonnegative_iff_discriminant (law : o.Laws) {a : A} (positive : o.lt o.ring.zero a)
    (b c : A) :
    Omega.Iff (∀ x y : A, o.le o.ring.zero (binaryForm o.ring a b c x y))
      (o.le (discriminant o.ring a b c) o.ring.zero) :=
  Omega.Iff.intro (OrderedRingOps.discrim_le_zero_of_nonneg law)
    (OrderedRingOps.nonneg_of_discrim_le_zero law positive)

/-- For arbitrary coefficients the form `a x² + b x y + c y²` is nonnegative for all `x` and `y`
exactly when `a ≥ 0`, `c ≥ 0` and `b² ≤ 4 a c`. For `a = 0` the third condition says that `b² ≤ 0`,
so `b = 0`. -/
theorem nonnegative_iff_coefficients (law : o.Laws) (a b c : A) :
    Omega.Iff (∀ x y : A, o.le o.ring.zero (binaryForm o.ring a b c x y))
      (Omega.And (o.le o.ring.zero a)
        (Omega.And (o.le o.ring.zero c)
          (o.le (o.ring.square b)
            (o.ring.mul (o.ring.mul (o.ring.add o.ring.two o.ring.two) a) c)))) :=
  OrderedRingOps.binaryForm_nonneg_iff law a b c

end D5.S3.LinearAlgebra.Matrix.OrderedRingBinaryForm
