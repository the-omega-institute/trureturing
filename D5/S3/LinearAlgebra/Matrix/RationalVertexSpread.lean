/- GID: D5/S3/LinearAlgebra/Matrix/RationalVertexSpread
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/RationalVertexSpread
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: For rational vectors of any length the product of two side spreads exceeds the normalized Gram determinant by a square divided by a product of squared lengths, which bounds the vertex spread by one and gives the right-angle law for spreads. -/

module
prelude
public import OmegaMath.Geometry.RationalSpread

/-! Side spreads and vertex spreads of three rational vectors in any dimension.

The theorems apply proofs from `Omega.Geometry.BargmannGram.RankOne` of OmegaMath. A vector is a
function on the natural numbers with exact rational values, of which the first `n` are its
coordinates. Rational numbers are exact finite ratios compared by value, and the inverse of zero is
zero. The spread of two vectors is `1 - ⟨a,b⟩² / (⟨a,a⟩⟨b,b⟩)`, and the vertex spread at `a` is the
normalized Gram determinant of `a`, `b`, `c` divided by the product of the spreads of `(a, b)` and
`(c, a)`. The vectors have nonzero length where the statements say so.
-/

noncomputable section

@[expose] public section

namespace D5.S3.LinearAlgebra.Matrix.RationalVertexSpread

open Omega.Geometry.BargmannGram.RankOne (dot normSq gram spread vertexSpread)

/-- For three vectors of nonzero length, the product of the two spreads at `a` exceeds the
normalized Gram determinant by the square of `⟨a,a⟩⟨b,c⟩ - ⟨a,b⟩⟨c,a⟩`, divided by
`⟨a,a⟩⟨b,b⟩ · ⟨c,c⟩⟨a,a⟩`. -/
theorem spread_product_sub_gram (n : Omega.Nat) (a b c : Omega.Nat → Omega.FiniteRatio)
    (ha : Omega.Not ((normSq n a).Equivalent Omega.FiniteRatio.zero))
    (hb : Omega.Not ((normSq n b).Equivalent Omega.FiniteRatio.zero))
    (hc : Omega.Not ((normSq n c).Equivalent Omega.FiniteRatio.zero)) :
    (((spread n a b).mul (spread n c a)).sub (gram n a b c)).Equivalent
      ((((normSq n a).mul (dot n b c)).sub ((dot n a b).mul (dot n c a))).square.mul
        (((normSq n a).mul (normSq n b)).mul ((normSq n c).mul (normSq n a))).inv) :=
  Omega.Geometry.BargmannGram.RankOne.spread_mul_sub_gram n a b c ha hb hc

/-- If the two spreads at `a` are nonzero, the vertex spread at `a` lies between zero and one. -/
theorem vertex_spread_mem_unit (n : Omega.Nat) (a b c : Omega.Nat → Omega.FiniteRatio)
    (ha : Omega.Not ((normSq n a).Equivalent Omega.FiniteRatio.zero))
    (hb : Omega.Not ((normSq n b).Equivalent Omega.FiniteRatio.zero))
    (hc : Omega.Not ((normSq n c).Equivalent Omega.FiniteRatio.zero))
    (hab : Omega.Not ((spread n a b).Equivalent Omega.FiniteRatio.zero))
    (hca : Omega.Not ((spread n c a).Equivalent Omega.FiniteRatio.zero)) :
    Omega.And (Omega.FiniteRatio.Le Omega.FiniteRatio.zero (vertexSpread n a b c))
      (Omega.FiniteRatio.Le (vertexSpread n a b c) Omega.FiniteRatio.one) :=
  Omega.Geometry.BargmannGram.RankOne.vertexSpread_mem_unit n a b c ha hb hc hab hca

/-- For three vectors of nonzero length whose two spreads at `a` are nonzero, the vertex spread at
`a` is one exactly when the angle at `a` is right, that is, `⟨a,a⟩⟨b,c⟩ = ⟨a,b⟩⟨c,a⟩`. -/
theorem vertex_spread_eq_one_iff (n : Omega.Nat) (a b c : Omega.Nat → Omega.FiniteRatio)
    (ha : Omega.Not ((normSq n a).Equivalent Omega.FiniteRatio.zero))
    (hb : Omega.Not ((normSq n b).Equivalent Omega.FiniteRatio.zero))
    (hc : Omega.Not ((normSq n c).Equivalent Omega.FiniteRatio.zero))
    (hab : Omega.Not ((spread n a b).Equivalent Omega.FiniteRatio.zero))
    (hca : Omega.Not ((spread n c a).Equivalent Omega.FiniteRatio.zero)) :
    Omega.Iff ((vertexSpread n a b c).Equivalent Omega.FiniteRatio.one)
      (((normSq n a).mul (dot n b c)).Equivalent ((dot n a b).mul (dot n c a))) :=
  Omega.Geometry.BargmannGram.RankOne.vertexSpread_eq_one_iff n a b c ha hb hc hab hca

/-- For three vectors of nonzero length, the spread opposite to `a` is the sum of the two spreads at
`a` minus their product exactly when `⟨a,a⟩⟨b,c⟩` is `⟨a,b⟩⟨c,a⟩` or its negative. The first case is
the right angle at `a`. -/
theorem spread_right_angle_law_iff (n : Omega.Nat) (a b c : Omega.Nat → Omega.FiniteRatio)
    (ha : Omega.Not ((normSq n a).Equivalent Omega.FiniteRatio.zero))
    (hb : Omega.Not ((normSq n b).Equivalent Omega.FiniteRatio.zero))
    (hc : Omega.Not ((normSq n c).Equivalent Omega.FiniteRatio.zero)) :
    Omega.Iff
      ((spread n b c).Equivalent
        (((spread n a b).add (spread n c a)).sub ((spread n a b).mul (spread n c a))))
      (Omega.Or
        (((normSq n a).mul (dot n b c)).Equivalent ((dot n a b).mul (dot n c a)))
        (((normSq n a).mul (dot n b c)).Equivalent ((dot n a b).mul (dot n c a)).neg)) :=
  Omega.Geometry.BargmannGram.RankOne.spread_pythagorean_iff n a b c ha hb hc

end D5.S3.LinearAlgebra.Matrix.RationalVertexSpread
