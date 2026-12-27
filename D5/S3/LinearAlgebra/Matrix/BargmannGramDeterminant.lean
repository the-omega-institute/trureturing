/- GID: D5/S3/LinearAlgebra/Matrix/BargmannGramDeterminant
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/BargmannGramDeterminant
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Scalings of the normalised triple product and Gram value of three quadruples, and the Gram value over a common denominator. -/

module
prelude
public import OmegaMath.Geometry.BargmannGram.Determinant
public import OmegaMath.Geometry.BargmannGram.Scaling

/-! The normalised Gram value of three integer quadruples: scaling by nonzero integers, and its form
over a common denominator.

For integer quadruples `a`, `b`, `c` the library defines
`kappa a b = (a·b)²/(|a|²|b|²)`,
`bargmann3 a b c = (a·b)(b·c)(c·a)/(|a|²|b|²|c|²)` and
`detGram3 a b c = 1 + 2 bargmann3 a b c - (kappa a b + kappa b c + kappa c a)`.
Values are signed ratios compared by `Omega.IntRatio.Equivalent`. The theorems apply proofs from
`Omega.Geometry.BargmannGram` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.LinearAlgebra.Matrix.BargmannGramDeterminant

open Omega
open Omega.Geometry.BargmannGram

/-- Multiplying each of three integer quadruples by its own nonzero integer, of either sign, leaves
the normalised triple product `(a·b)(b·c)(c·a)/(|a|²|b|²|c|²)` unchanged. -/
theorem bargmann_triple_scale (a b c : Quad4) (k l m : Omega.Int)
    (hk : Omega.Not (Omega.Eq k Int.zero)) (hl : Omega.Not (Omega.Eq l Int.zero))
    (hm : Omega.Not (Omega.Eq m Int.zero)) :
    IntRatio.Equivalent
      (bargmann3 (Quad4.scale k a) (Quad4.scale l b) (Quad4.scale m c)) (bargmann3 a b c) :=
  bargmann3_scale a b c k l m hk hl hm

/-- Under the same scalings the value `1 + 2B - (κ(a,b) + κ(b,c) + κ(c,a))` is unchanged, where `B`
is the normalised triple product and `κ` the squared normalised dot product. -/
theorem gram_triple_scale (a b c : Quad4) (k l m : Omega.Int)
    (hk : Omega.Not (Omega.Eq k Int.zero)) (hl : Omega.Not (Omega.Eq l Int.zero))
    (hm : Omega.Not (Omega.Eq m Int.zero)) :
    IntRatio.Equivalent
      (detGram3 (Quad4.scale k a) (Quad4.scale l b) (Quad4.scale m c)) (detGram3 a b c) :=
  detGram3_scale a b c k l m hk hl hm

/-- For nonzero quadruples write `A`, `B`, `C` for the squared lengths of `a`, `b`, `c` and
`p = a·b`, `q = b·c`, `r = c·a`. Then `detGram3 a b c` equals
`(ABC + 2pqr - (p²C + q²A + r²B))/(ABC)`. The numerator is the expansion of the determinant of the
three by three matrix of dot products. -/
theorem gram_triple_value (a b c : Quad4) (ha : Omega.Not (Omega.Eq a Quad4.zero))
    (hb : Omega.Not (Omega.Eq b Quad4.zero)) (hc : Omega.Not (Omega.Eq c Quad4.zero)) :
    IntRatio.Equivalent (detGram3 a b c)
      (IntRatio.value
        (((((a.dot a).mul (b.dot b)).mul (c.dot c)).add
            (Omega.Int.two.mul (((a.dot b).mul (b.dot c)).mul (c.dot a)))).sub
          ((((Omega.Int.square (a.dot b)).mul (c.dot c)).add
              ((Omega.Int.square (b.dot c)).mul (a.dot a))).add
            ((Omega.Int.square (c.dot a)).mul (b.dot b))))
        ((a.normSq.mul b.normSq).mul c.normSq)) :=
  detGram3_value a b c ha hb hc

end D5.S3.LinearAlgebra.Matrix.BargmannGramDeterminant
