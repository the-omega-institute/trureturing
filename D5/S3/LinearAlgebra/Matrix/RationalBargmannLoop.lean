/- GID: D5/S3/LinearAlgebra/Matrix/RationalBargmannLoop
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/RationalBargmannLoop
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The cyclic product of overlaps of three rational vectors of any length is a trace of projections, squares to the product of the squared overlaps and gives the normalized Gram determinant. -/

module
prelude
public import OmegaMath.Geometry.RationalSpread

/-! The cyclic three-point invariant and the normalized Gram determinant in any dimension.

The theorems apply proofs from `Omega.Geometry.BargmannGram.RankOne` and `Omega.GramDeterminant` of
OmegaMath. A vector is a function on the natural numbers with exact rational values, of which the
first `n` are its coordinates, and `dot n` is the usual pairing of these coordinates. Rational
numbers are exact finite ratios compared by value, and the inverse of zero is zero.

For vectors `a`, `b` and `c`, `overlap n a b` is `⟨a,b⟩² / (⟨a,a⟩⟨b,b⟩)`, `loop n a b c` is
`⟨a,b⟩⟨b,c⟩⟨c,a⟩ / (⟨a,a⟩⟨b,b⟩⟨c,c⟩)`, and `gram n a b c` is the determinant of the three by three
matrix of pairings divided by `⟨a,a⟩⟨b,b⟩⟨c,c⟩`.
-/

noncomputable section

@[expose] public section

namespace D5.S3.LinearAlgebra.Matrix.RationalBargmannLoop

open Omega.Geometry.BargmannGram.RankOne (dot normSq projection overlap loop gram scale)

/-- Multiplying each of the three vectors by a nonzero rational number, of either sign, does not
change the cyclic invariant. -/
theorem loop_scale (n : Omega.Nat) (a b c : Omega.Nat → Omega.FiniteRatio)
    (k l m : Omega.FiniteRatio) (hk : Omega.Not (k.Equivalent Omega.FiniteRatio.zero))
    (hl : Omega.Not (l.Equivalent Omega.FiniteRatio.zero))
    (hm : Omega.Not (m.Equivalent Omega.FiniteRatio.zero)) :
    (loop n (scale k a) (scale l b) (scale m c)).Equivalent (loop n a b c) :=
  Omega.Geometry.BargmannGram.RankOne.loop_scale n a b c k l m hk hl hm

/-- Multiplying each of the three vectors by a nonzero rational number, of either sign, does not
change the normalized Gram determinant. -/
theorem gram_scale (n : Omega.Nat) (a b c : Omega.Nat → Omega.FiniteRatio)
    (k l m : Omega.FiniteRatio) (hk : Omega.Not (k.Equivalent Omega.FiniteRatio.zero))
    (hl : Omega.Not (l.Equivalent Omega.FiniteRatio.zero))
    (hm : Omega.Not (m.Equivalent Omega.FiniteRatio.zero)) :
    (gram n (scale k a) (scale l b) (scale m c)).Equivalent (gram n a b c) :=
  Omega.Geometry.BargmannGram.RankOne.gram_scale n a b c k l m hk hl hm

/-- The square of the cyclic invariant is the product of the three squared overlaps. -/
theorem loop_square (n : Omega.Nat) (a b c : Omega.Nat → Omega.FiniteRatio) :
    (loop n a b c).square.Equivalent
      (((overlap n a b).mul (overlap n b c)).mul (overlap n c a)) :=
  Omega.Geometry.BargmannGram.RankOne.loop_sq n a b c

/-- The trace of the product of the projections `v vᵀ / ⟨v,v⟩` onto the lines of `a`, `b` and `c`
is the cyclic invariant. -/
theorem projection_loop_trace (n : Omega.Nat) (a b c : Omega.Nat → Omega.FiniteRatio) :
    (Omega.RangeMatrix.trace Omega.rationalRing n
      (Omega.RangeMatrix.product Omega.rationalRing n
        (Omega.RangeMatrix.product Omega.rationalRing n (projection n a) (projection n b))
        (projection n c))).Equivalent (loop n a b c) :=
  Omega.Geometry.BargmannGram.RankOne.trace_projection_triple n a b c

/-- Over every commutative ring the determinant of the symmetric matrix with diagonal `x`, `y`,
`z` and entries `p`, `q`, `s` at the positions `(1,2)`, `(2,3)`, `(3,1)` is
`xyz + 2pqs - (p²z + q²x + s²y)`. -/
theorem symmetric_determinant {A : Type} {relation : A → A → Prop}
    (r : Omega.CommRingOps A relation) (law : r.Laws) (x y z p q s : A) :
    r.eqv (Omega.GramDeterminant.det3 r x p s p y q s q z)
      (r.sub (r.add (r.mul (r.mul x y) z) (r.mul r.two (r.mul (r.mul p q) s)))
        (r.add (r.add (r.mul (r.square p) z) (r.mul (r.square q) x)) (r.mul (r.square s) y))) :=
  Omega.GramDeterminant.det3_symmetric r law x y z p q s

/-- For three vectors of nonzero length the normalized Gram determinant is
`1 + 2B - (κ(a,b) + κ(b,c) + κ(c,a))`, where `B` is the cyclic invariant and `κ` the squared
overlap. -/
theorem gram_closed_form (n : Omega.Nat) (a b c : Omega.Nat → Omega.FiniteRatio)
    (ha : Omega.Not ((normSq n a).Equivalent Omega.FiniteRatio.zero))
    (hb : Omega.Not ((normSq n b).Equivalent Omega.FiniteRatio.zero))
    (hc : Omega.Not ((normSq n c).Equivalent Omega.FiniteRatio.zero)) :
    (gram n a b c).Equivalent
      ((Omega.FiniteRatio.one.add (Omega.rationalRing.two.mul (loop n a b c))).sub
        (((overlap n a b).add (overlap n b c)).add (overlap n c a))) :=
  Omega.Geometry.BargmannGram.RankOne.gram_closed n a b c ha hb hc

/-- The normalized Gram determinant of three vectors, the first of nonzero length, is
nonnegative. -/
theorem gram_nonnegative (n : Omega.Nat) (a b c : Omega.Nat → Omega.FiniteRatio)
    (ha : Omega.Not ((normSq n a).Equivalent Omega.FiniteRatio.zero)) :
    Omega.FiniteRatio.Le Omega.FiniteRatio.zero (gram n a b c) :=
  Omega.Geometry.BargmannGram.RankOne.gram_nonneg n a b c ha

end D5.S3.LinearAlgebra.Matrix.RationalBargmannLoop
