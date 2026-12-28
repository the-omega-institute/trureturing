/- GID: D5/S3/Algebra/QuadraticNormOne/FiniteOrders
   generality: G
   mirror-B: D5/B/S3/Algebra/QuadraticNormOne/FiniteOrders
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The elements of finite order in a quadratic algebra have order 1, 2, 3, 4 or 6, which is read off from trace and norm, the discriminant decides which orders occur, and over the rational numbers the elements of finite order in two such algebras are listed. -/

module
prelude
public import OmegaMath.Algebra.QuadraticExt.FiniteOrderExamples

/-! Elements of finite order in an algebra `x + y t` with `t² = b t + c`.

The coefficients lie in a commutative ring, or in a field, given by operations and a relation that
plays the part of equality. The trace of `x + y t` is `2 x + b y`, its norm is `x² + b x y - c y²`,
and the discriminant is `b² + 4 c`.

`IntegersClosed` says that only the integer zero becomes zero in the ring, and that every root of a
monic polynomial with integer coefficients is an integer. `TorsionFree` says that a nonzero integer
multiple of `x` is zero only for `x = 0`. In a field it follows from `IntegersClosed`.
`IsOfFinOrder z` says that some positive power of `z` is one, and `HasOrder z n` that `n` is the
least positive exponent with this property.

The theorems apply proofs from `Omega.QuadPoly` and `Omega.FiniteRatio` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Algebra.QuadraticNormOne.FiniteOrders

open Omega
open Omega.QuadPoly (Equivalent ring trace norm discriminant alpha pair)

variable {A : Type} {relation : A → A → Prop} {b c : A}

/-- Orders from trace and norm. Over a commutative ring without additive torsion in which the
integers are integrally closed, `z` has order 2 exactly when `z = -1` or `z` has norm `-1` and trace
`0`. It has order 3, 4 or 6 exactly when its norm is `1` and its trace is `-1`, `0` or `1`. Every
element of finite order has order 1, 2, 3, 4 or 6. -/
theorem order_classification {r : CommRingOps A relation} (law : r.Laws)
    (closed : r.IntegersClosed) (free : r.TorsionFree) (z : QuadPoly A b c) :
    Omega.And
      (Omega.Iff ((ring r).HasOrder z 2)
        (Omega.Or (Equivalent r z (QuadPoly.neg r (QuadPoly.one r)))
          (Omega.And (r.eqv (norm r z) (r.neg r.one)) (r.eqv (trace r z) r.zero))))
      (Omega.And
        (Omega.Iff ((ring r).HasOrder z 3)
          (Omega.And (r.eqv (norm r z) r.one) (r.eqv (trace r z) (r.neg r.one))))
        (Omega.And
          (Omega.Iff ((ring r).HasOrder z 4)
            (Omega.And (r.eqv (norm r z) r.one) (r.eqv (trace r z) r.zero)))
          (Omega.And
            (Omega.Iff ((ring r).HasOrder z 6)
              (Omega.And (r.eqv (norm r z) r.one) (r.eqv (trace r z) r.one)))
            ((ring r).IsOfFinOrder z →
              Omega.Or ((ring r).HasOrder z 1) (Omega.Or ((ring r).HasOrder z 2)
                (Omega.Or ((ring r).HasOrder z 3)
                  (Omega.Or ((ring r).HasOrder z 4) ((ring r).HasOrder z 6)))))))) :=
  let orders := QuadPoly.orderOf_classification law closed free z
  Omega.And.intro orders.left (Omega.And.intro orders.right.left
    (Omega.And.intro orders.right.right.left (Omega.And.intro orders.right.right.right.left
      orders.right.right.right.right.left)))

variable {f : FieldOps A relation}

/-- Which orders occur. Over a field in which the integers are integrally closed, with the
discriminant `D`, an element of order 4 exists exactly when `-D` is the square of a nonzero element.
Elements of order 3 exist exactly when `-3 D` is such a square, and so do elements of order 6. An
element of order 2 other than `-1` exists exactly when `D` is such a square. -/
theorem order_exists_iff (law : f.Laws) (closed : f.ring.IntegersClosed) :
    Omega.And
      (Omega.Iff (Omega.Exists fun z : QuadPoly A b c => (ring f.ring).HasOrder z 4)
        (Omega.Exists fun s => Omega.And (Omega.Not (f.ring.eqv s f.ring.zero))
          (f.ring.eqv (f.ring.square s) (f.ring.neg (discriminant f.ring b c)))))
      (Omega.And
        (Omega.Iff (Omega.Exists fun z : QuadPoly A b c => (ring f.ring).HasOrder z 3)
          (Omega.Exists fun s => Omega.And (Omega.Not (f.ring.eqv s f.ring.zero))
            (f.ring.eqv (f.ring.square s) (f.ring.neg
              (f.ring.mul (f.ring.add f.ring.two f.ring.one) (discriminant f.ring b c))))))
        (Omega.And
          (Omega.Iff (Omega.Exists fun z : QuadPoly A b c => (ring f.ring).HasOrder z 6)
            (Omega.Exists fun s => Omega.And (Omega.Not (f.ring.eqv s f.ring.zero))
              (f.ring.eqv (f.ring.square s) (f.ring.neg
                (f.ring.mul (f.ring.add f.ring.two f.ring.one) (discriminant f.ring b c))))))
          (Omega.Iff
            (Omega.Exists fun z : QuadPoly A b c => Omega.And ((ring f.ring).HasOrder z 2)
              (Omega.Not (Equivalent f.ring z (QuadPoly.neg f.ring (QuadPoly.one f.ring)))))
            (Omega.Exists fun s => Omega.And (Omega.Not (f.ring.eqv s f.ring.zero))
              (f.ring.eqv (f.ring.square s) (discriminant f.ring b c)))))) :=
  QuadPoly.exists_orderOf_iff law closed

/-- Let `D` be the discriminant and let `s` be nonzero with `s² = -D`. Over a field in which the
integers are integrally closed the elements of finite order are exactly `1`, `-1`,
`(2 t - b) / s` and its negative. -/
theorem finite_order_iff_square_neg_discriminant (law : f.Laws) (closed : f.ring.IntegersClosed)
    {s : A} (nonzero : Omega.Not (f.ring.eqv s f.ring.zero))
    (square : f.ring.eqv (f.ring.square s) (f.ring.neg (discriminant f.ring b c)))
    (z : QuadPoly A b c) :
    Omega.Iff ((ring f.ring).IsOfFinOrder z)
      (Omega.Or (Equivalent f.ring z (QuadPoly.one f.ring))
        (Omega.Or (Equivalent f.ring z (QuadPoly.neg f.ring (QuadPoly.one f.ring)))
          (Omega.Or
            (Equivalent f.ring z (pair (f.ring.mul (f.ring.neg b) (f.inv s))
              (f.ring.mul f.ring.two (f.inv s))))
            (Equivalent f.ring z (QuadPoly.neg f.ring
              (pair (f.ring.mul (f.ring.neg b) (f.inv s))
                (f.ring.mul f.ring.two (f.inv s)))))))) :=
  QuadPoly.isOfFinOrder_iff_of_sq_eq_neg_discr law closed nonzero square z

/-- Let `D` be the discriminant and let `s` be nonzero with `s² = -3 D`. Over a field in which the
integers are integrally closed the elements of finite order are exactly `1`, `-1` and the elements
whose trace is `1` or `-1` and whose coefficient of `t` is `3 / s` or `-3 / s`. -/
theorem finite_order_iff_square_neg_three_discriminant (law : f.Laws)
    (closed : f.ring.IntegersClosed) {s : A} (nonzero : Omega.Not (f.ring.eqv s f.ring.zero))
    (square : f.ring.eqv (f.ring.square s) (f.ring.neg
      (f.ring.mul (f.ring.add f.ring.two f.ring.one) (discriminant f.ring b c))))
    (z : QuadPoly A b c) :
    Omega.Iff ((ring f.ring).IsOfFinOrder z)
      (Omega.Or (Equivalent f.ring z (QuadPoly.one f.ring))
        (Omega.Or (Equivalent f.ring z (QuadPoly.neg f.ring (QuadPoly.one f.ring)))
          (Omega.And
            (Omega.Or (f.ring.eqv (trace f.ring z) f.ring.one)
              (f.ring.eqv (trace f.ring z) (f.ring.neg f.ring.one)))
            (Omega.Or
              (f.ring.eqv z.linear
                (f.ring.mul (f.ring.add f.ring.two f.ring.one) (f.inv s)))
              (f.ring.eqv z.linear (f.ring.neg
                (f.ring.mul (f.ring.add f.ring.two f.ring.one) (f.inv s)))))))) :=
  QuadPoly.isOfFinOrder_iff_of_sq_eq_neg_three_mul_discr law closed nonzero square z

/-- The rational numbers as coefficients. The integers are integrally closed in them. For `i² = -1`
the elements `x + y i` of finite order are exactly `1`, `-1`, `i` and `-i`. For `t² = t - 1` the
elements `x + y t` of finite order are exactly `1`, `-1`, `t`, `-t`, `t - 1` and `1 - t`. -/
theorem rational_finite_order_lists :
    Omega.And rationalRing.IntegersClosed
      (Omega.And
        (∀ z : QuadPoly FiniteRatio rationalRing.zero (rationalRing.neg rationalRing.one),
          Omega.Iff ((ring rationalRing).IsOfFinOrder z)
            (Omega.Or (Equivalent rationalRing z (QuadPoly.one rationalRing))
              (Omega.Or
                (Equivalent rationalRing z (QuadPoly.neg rationalRing (QuadPoly.one rationalRing)))
                (Omega.Or (Equivalent rationalRing z (alpha rationalRing))
                  (Equivalent rationalRing z
                    (QuadPoly.neg rationalRing (alpha rationalRing)))))))
        (∀ z : QuadPoly FiniteRatio rationalRing.one (rationalRing.neg rationalRing.one),
          Omega.Iff ((ring rationalRing).IsOfFinOrder z)
            (Omega.Or (Equivalent rationalRing z (QuadPoly.one rationalRing))
              (Omega.Or
                (Equivalent rationalRing z (QuadPoly.neg rationalRing (QuadPoly.one rationalRing)))
                (Omega.Or (Equivalent rationalRing z (alpha rationalRing))
                  (Omega.Or
                    (Equivalent rationalRing z (QuadPoly.neg rationalRing (alpha rationalRing)))
                    (Omega.Or
                      (Equivalent rationalRing z (QuadPoly.sub rationalRing (alpha rationalRing)
                        (QuadPoly.one rationalRing)))
                      (Equivalent rationalRing z (QuadPoly.sub rationalRing
                        (QuadPoly.one rationalRing) (alpha rationalRing)))))))))) :=
  Omega.And.intro FiniteRatio.integersClosed
    (Omega.And.intro QuadPoly.rational_gaussian_isOfFinOrder_iff
      QuadPoly.rational_eisenstein_isOfFinOrder_iff)

end D5.S3.Algebra.QuadraticNormOne.FiniteOrders
