/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/CertificateCore
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/CertificateCore
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/NegativeGapCurvature.attained_gap_deriv2_neg; instance=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/CertificateLow.entries_checked
   digest: Outward-rounded rational boxes check the factored curvature expression on closed subdivisions. -/

import Mathlib.Logic.Function.Basic
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWideGapComparison

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CertificateCore

open AnchoredSamplingWideGapComparison
  (RationalBox ProfileExpr scale anchor ratio radical invDen invDenDerivative curvature mixed)
open AnchoredSamplingWideGapComparison.ProfileExpr (sqrtEnclosure)
open scoped AnchoredSamplingWideGapComparison

def grid : ℚ := 10 ^ 12

def roundBox (p : RationalBox) : RationalBox :=
  ⟨(⌊p.lo * grid⌋ : ℚ) / grid, (⌈p.hi * grid⌉ : ℚ) / grid⟩


def enclosure (boxes : Nat → RationalBox) : ProfileExpr → Option RationalBox
  | .var i => some (roundBox (boxes i))
  | .rat q => some (roundBox (RationalBox.point q))
  | .add a b => do return roundBox (RationalBox.add (← enclosure boxes a) (← enclosure boxes b))
  | .sub a b => do return roundBox (RationalBox.sub (← enclosure boxes a) (← enclosure boxes b))
  | .mul a b => do return roundBox (RationalBox.mul (← enclosure boxes a) (← enclosure boxes b))
  | .div a b => do
    let A ← enclosure boxes a
    let B ← enclosure boxes b
    if 0 < B.lo then some (roundBox (RationalBox.div A B)) else none
  | .neg a => do return roundBox (RationalBox.neg (← enclosure boxes a))
  | .pow a n => do
    let A ← enclosure boxes a
    if 0 ≤ A.lo then some (roundBox (RationalBox.pow A n)) else none
  | .sqrt a => do return roundBox (← sqrtEnclosure (← enclosure boxes a))


def midpoint (box : RationalBox) : ℚ := (box.lo + box.hi) / 2

def lowerHalf (box : RationalBox) : RationalBox := ⟨box.lo, midpoint box⟩

def upperHalf (box : RationalBox) : RationalBox := ⟨midpoint box, box.hi⟩


def R₂ (r : ProfileExpr) : ProfileExpr :=
  2/r^3 + 6/r^4 + 2/(1-r)^3

def R₃ (r : ProfileExpr) : ProfileExpr :=
  -(6/r^4) - 24/r^5 + 6/(1-r)^4

def Ctt (r : ProfileExpr) : ProfileExpr :=
  -(1/(4*(1-r)^2*(radical r)^3)) - 3*scale/(8*(1-r)*(radical r)^5)

def Crt (r : ProfileExpr) : ProfileExpr :=
  -((r*R₂ r+2*invDenDerivative r)/(2*radical r)) -
    scale*(invDen r+r*invDenDerivative r)/(2*(radical r)^3) -
    3*scale^2*r*invDen r/(8*(radical r)^5)-1/(2*r^3)

def Crr (r : ProfileExpr) : ProfileExpr :=
  (1+radical r)*R₃ r - 3*scale*R₂ r/(2*radical r) -
    3*scale^2*invDenDerivative r/(4*(radical r)^3) -
    3*scale^3*invDen r/(8*(radical r)^5)+3*scale/(2*r^4)

def aPrime : ProfileExpr := -mixed anchor / curvature anchor
def aSecond : ProfileExpr :=
  -(Ctt anchor+2*Crt anchor*aPrime+Crr anchor*(aPrime*aPrime))/curvature anchor

def separation := anchor - ratio

def firstScaleDifference : ProfileExpr :=
  let sa := radical anchor
  let sb := radical ratio
  let va := anchor*(1-anchor)*sa
  let vb := ratio*(1-ratio)*sb
  (scale*ratio*(1-ratio)/(sa+sb)+(anchor+ratio-1)*sa)/(2*va*vb) - 1/(4*anchor*ratio)

def secondScaleDifference : ProfileExpr :=
  let sa := radical anchor
  let sb := radical ratio
  let va := (1-anchor)*sa^3
  let vb := (1-ratio)*sb^3
  (sa^3+(1-ratio)*scale*(sb^2+sa*sb+sa^2)/(sa+sb))/(4*va*vb)

def positiveGap : ProfileExpr :=
  let sa := radical anchor
  let sb := radical ratio
  let va := anchor^2*(1-anchor)
  let vb := ratio^2*(1-ratio)
  ((1+sa)*(anchor+ratio-(anchor^2+anchor*ratio+ratio^2))/(va*vb) +
    scale/((sa+sb)*vb) - scale/(4*anchor*ratio))/separation

def curvatureNumerator : ProfileExpr :=
  separation*secondScaleDifference - mixed anchor*aPrime -
    4*firstScaleDifference*aPrime + (6*(aPrime*aPrime)-2*separation*aSecond)*positiveGap


def roundedLeaf (B : Fin 3 → RationalBox) : Bool :=
  match enclosure (fun i => if i = 0 then B 0 else if i = 1 then B 1 else B 2)
      curvatureNumerator with
  | none => false
  | some out => decide (out.hi ≤ -(1/10^9 : ℚ))



abbrev Box := Fin 3 → RationalBox

inductive VerificationTree where
  | leaf
  | split (axis : Fin 3) (lower upper : VerificationTree)

def lowerPart (B : Box) (i : Fin 3) : Box :=
  Function.update B i (lowerHalf (B i))

def upperPart (B : Box) (i : Fin 3) : Box :=
  Function.update B i (upperHalf (B i))

def VerificationTree.check : VerificationTree → Box → Bool
  | .leaf, B => roundedLeaf B
  | .split i l u, B => l.check (lowerPart B i) && u.check (upperPart B i)

/-- The exact scale, anchor, and ratio endpoints of an optimizer cell. -/
def rootBox (tLo denom tHi aLo aHi bLo bHi : ℕ) : Box := fun i =>
  if i.val = 0 then ⟨(tLo : ℚ) / denom, (tHi : ℚ) / denom⟩
  else if i.val = 1 then ⟨(aLo : ℚ) / 10^6, (aHi : ℚ) / 10^6⟩
  else ⟨(bLo : ℚ) / 10^4, (bHi : ℚ) / 10^4⟩

def entryCheck (pair : Box × VerificationTree) : Bool :=
  pair.2.check pair.1

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CertificateCore
