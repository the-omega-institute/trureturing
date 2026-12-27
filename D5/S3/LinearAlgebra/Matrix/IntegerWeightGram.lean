/- GID: D5/S3/LinearAlgebra/Matrix/IntegerWeightGram
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/IntegerWeightGram
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact criteria over any linearly ordered commutative ring for the form (p + q)² + h² + 2 h (p a + q b) to be nonnegative at all integer weights within given bounds. -/

module
prelude
public import OmegaMath.Algebra.OrderedRing.IntegerGram

/-! Bounded integer weights for two readings.

Three points have the entries `1` between the first two, `a` between the first and the third and `b`
between the second and the third. At the weights `p`, `q`, `h` their form is
`(p + q)² + h² + 2 h (p a + q b)`, written `gramValue r a b p q h`. The readings `a` and `b` lie in
an arbitrary linearly ordered commutative ring. The weights are integers, sent into that ring by
`o.ring.intCast`. The words `intOrdered.abs` and `intOrdered.min` mean the absolute value and the
minimum of integers.

An ordered ring is given by its operations `o.ring`, a relation `o.ring.eqv` that plays the part of
equality, an order `o.le` and a Boolean test for the order. The integers and the exact finite
ratios, compared by value, are examples.

The theorems apply proofs from `Omega.OrderedRingOps` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.LinearAlgebra.Matrix.IntegerWeightGram

open Omega
open Omega.OrderedRingOps (gramValue)

variable {A : Type} {relation : A → A → Prop} {o : OrderedRingOps A relation}

/-- One bound for all three weights. Let `B` be a positive integer and let `d = |a - b|`. The form
`(p + q)² + h² + 2 h (p a + q b)` is nonnegative for all integers `p`, `q`, `h` of absolute value at
most `B` exactly when `2 B d ≤ 1`, `B d ≤ 1 - min(a, b)` and `B d ≤ 1 + max(a, b)`. -/
theorem equal_bound_iff (law : o.Laws) (B : Omega.Int) (positive : Omega.Int.zero.lt B)
    (a b : A) :
    Omega.Iff
      (∀ p q h : Omega.Int, (intOrdered.abs p).le B → (intOrdered.abs q).le B →
        (intOrdered.abs h).le B → o.le o.ring.zero
          (gramValue o.ring a b (o.ring.intCast p) (o.ring.intCast q) (o.ring.intCast h)))
      (Omega.And
        (o.le (o.ring.mul (o.ring.mul o.ring.two (o.ring.intCast B))
          (o.abs (o.ring.sub a b))) o.ring.one)
        (Omega.And
          (o.le (o.ring.mul (o.ring.intCast B) (o.abs (o.ring.sub a b)))
            (o.ring.sub o.ring.one (o.min a b)))
          (o.le (o.ring.mul (o.ring.intCast B) (o.abs (o.ring.sub a b)))
            (o.ring.add o.ring.one (o.max a b))))) :=
  OrderedRingOps.integer_gram_nonneg_iff law B positive a b

/-- The differences that remain possible under one bound. Let `B` be a positive integer. Two
readings `a` and `b` between zero and one with `|a - b| = d` that keep the form
`(p + q)² + h² + 2 h (p a + q b)` nonnegative for all integers `p`, `q`, `h` of absolute value at
most `B` exist exactly when `0 ≤ d` and `2 B d ≤ 1`. -/
theorem equal_bound_difference_iff (law : o.Laws) (B : Omega.Int)
    (positive : Omega.Int.zero.lt B) (d : A) :
    Omega.Iff
      (Omega.Exists fun a : A => Omega.Exists fun b : A =>
        Omega.And (Omega.And (o.le o.ring.zero a) (o.le a o.ring.one))
          (Omega.And (Omega.And (o.le o.ring.zero b) (o.le b o.ring.one))
            (Omega.And (o.ring.eqv (o.abs (o.ring.sub a b)) d)
              (∀ p q h : Omega.Int, (intOrdered.abs p).le B → (intOrdered.abs q).le B →
                (intOrdered.abs h).le B → o.le o.ring.zero
                  (gramValue o.ring a b (o.ring.intCast p) (o.ring.intCast q)
                    (o.ring.intCast h))))))
      (Omega.And (o.le o.ring.zero d)
        (o.le (o.ring.mul (o.ring.mul o.ring.two (o.ring.intCast B)) d) o.ring.one)) :=
  OrderedRingOps.exists_integer_gram_gap_iff law B positive d

/-- A separate bound for each of the two readings and no bound on `h`. Let `y ≤ x`, let `P` and `Q`
be nonnegative integers with `P + Q ≥ 1`, and let `d = x - y`. The form
`(p + q)² + h² + 2 h (p x + q y)` is nonnegative for all integers `p`, `q`, `h` with `|p| ≤ P` and
`|q| ≤ Q` exactly when `2 min(P, Q) d ≤ 1`, `min(P, Q + 1) d ≤ 1 - y` and
`min(Q, P + 1) d ≤ 1 + x`. -/
theorem separate_bounds_iff (law : o.Laws) (P Q : Omega.Int)
    (nonnegativeP : Omega.Int.zero.le P) (nonnegativeQ : Omega.Int.zero.le Q)
    (positiveSum : Omega.Int.one.le (P.add Q)) {x y : A} (ordered : o.le y x) :
    Omega.Iff
      (∀ p q h : Omega.Int, (intOrdered.abs p).le P → (intOrdered.abs q).le Q →
        o.le o.ring.zero
          (gramValue o.ring x y (o.ring.intCast p) (o.ring.intCast q) (o.ring.intCast h)))
      (Omega.And
        (o.le (o.ring.mul (o.ring.mul o.ring.two (o.ring.intCast (intOrdered.min P Q)))
          (o.ring.sub x y)) o.ring.one)
        (Omega.And
          (o.le (o.ring.mul (o.ring.intCast (intOrdered.min P (Q.add Omega.Int.one)))
            (o.ring.sub x y)) (o.ring.sub o.ring.one y))
          (o.le (o.ring.mul (o.ring.intCast (intOrdered.min Q (P.add Omega.Int.one)))
            (o.ring.sub x y)) (o.ring.add o.ring.one x)))) :=
  OrderedRingOps.integer_gram_unequal_cap_nonneg_iff law P Q nonnegativeP nonnegativeQ positiveSum
    ordered

end D5.S3.LinearAlgebra.Matrix.IntegerWeightGram
