/- GID: D5/S3/Quantum/AURICOmega/ProjectiveCircle/CayleyGroupLaw
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/ProjectiveCircle/CayleyGroupLaw
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The product, fibers and range of the Cayley map on the rational projective line. -/

module
prelude
public import OmegaMath.Projective.Circle

namespace D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw

open Omega.Projective.Circle
open Omega (IntRatio)

/-- The product of two nonzero pairs is a nonzero pair. -/
public theorem projective_mul_nonzero (p₁ q₁ p₂ q₂ : Omega.Int)
    (h₁ : Nonzero p₁ q₁) (h₂ : Nonzero p₂ q₂) :
    Nonzero (projectiveMul p₁ q₁ p₂ q₂).p (projectiveMul p₁ q₁ p₂ q₂).q :=
  Omega.Projective.Circle.projective_mul_nonzero p₁ q₁ p₂ q₂ h₁ h₂

/-- The product of pairs is commutative. -/
public theorem projective_mul_comm (a b : Coordinates) : Omega.Eq (a.mul b) (b.mul a) :=
  Omega.Projective.Circle.Coordinates.mul_comm a b

/-- The product of pairs is associative. -/
public theorem projective_mul_assoc (a b c : Coordinates) :
    Omega.Eq ((a.mul b).mul c) (a.mul (b.mul c)) :=
  Omega.Projective.Circle.Coordinates.mul_assoc a b c

/-- Squaring is multiplicative. In coordinates this is the integer composition law for the
Cayley numerators `q² - p²` and `2pq`. -/
public theorem projective_mul_square (a b : Coordinates) :
    Omega.Eq ((a.mul b).mul (a.mul b)) ((a.mul a).mul (b.mul b)) :=
  Omega.Projective.Circle.Coordinates.mul_square a b

/-- The Cayley map turns the product of pairs into multiplication on the circle. -/
public theorem cayley_compose (p₁ q₁ p₂ q₂ : Omega.Int) :
    let a := projectiveMul p₁ q₁ p₂ q₂
    let X₁ := cayleyX p₁ q₁
    let Y₁ := cayleyY p₁ q₁
    let X₂ := cayleyX p₂ q₂
    let Y₂ := cayleyY p₂ q₂
    Omega.And (IntRatio.Equivalent (cayleyX a.p a.q) ((X₁.mul X₂).sub (Y₁.mul Y₂)))
      (IntRatio.Equivalent (cayleyY a.p a.q) ((Y₁.mul X₂).add (X₁.mul Y₂))) :=
  Omega.Projective.Circle.cayley_compose p₁ q₁ p₂ q₂

/-- Two nonzero pairs have the same Cayley image exactly when they are proportional. -/
public theorem cayley_equivalent_iff (p q r s : Omega.Int) (h₁ : Nonzero p q) (h₂ : Nonzero r s) :
    Omega.Iff (Omega.And (IntRatio.Equivalent (cayleyX p q) (cayleyX r s))
      (IntRatio.Equivalent (cayleyY p q) (cayleyY r s))) (ProjectivelyEquivalent p q r s) :=
  Omega.Projective.Circle.cayley_equivalent_iff p q r s h₁ h₂

/-- Every rational point of the unit circle is the Cayley image of a nonzero pair. -/
public theorem cayley_surjective (x y : IntRatio)
    (unit : IntRatio.Equivalent ((x.mul x).add (y.mul y)) (IntRatio.ofInt Omega.Int.one)) :
    Omega.Exists fun (p : Omega.Int) => Omega.Exists fun (q : Omega.Int) =>
      Omega.And (Nonzero p q) (Omega.And (IntRatio.Equivalent (cayleyX p q) x)
        (IntRatio.Equivalent (cayleyY p q) y)) :=
  Omega.Projective.Circle.cayley_surjective x y unit

end D5.S3.Quantum.AURICOmega.ProjectiveCircle.CayleyGroupLaw
