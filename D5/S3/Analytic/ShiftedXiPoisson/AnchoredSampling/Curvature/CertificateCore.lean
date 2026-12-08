/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/CertificateCore
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/CertificateCore
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/NegativeGapCurvature.attained_gap_deriv2_neg; instance=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/CertificateLow.entries_checked
   digest: Outward-rounded rational boxes check the factored curvature expression on closed subdivisions. -/

import Init.Data.Nat.Sqrt.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Rat.Floor

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CertificateCore


structure RationalBox where
  lo : ℚ
  hi : ℚ

namespace RoundedBox

def point (q : ℚ) : RationalBox := ⟨q,q⟩

def add (p q : RationalBox) : RationalBox := ⟨p.lo+q.lo,p.hi+q.hi⟩
def neg (p : RationalBox) : RationalBox := ⟨-p.hi,-p.lo⟩
def sub (p q : RationalBox) : RationalBox := add p (neg q)
def mul (p q : RationalBox) : RationalBox :=
  ⟨min (min (p.lo*q.lo) (p.lo*q.hi)) (min (p.hi*q.lo) (p.hi*q.hi)),
   max (max (p.lo*q.lo) (p.lo*q.hi)) (max (p.hi*q.lo) (p.hi*q.hi))⟩
def recip (p : RationalBox) : RationalBox := ⟨1/p.hi,1/p.lo⟩
def div (p q : RationalBox) : RationalBox := mul p (recip q)
def pow (p : RationalBox) (n : ℕ) : RationalBox := ⟨p.lo^n,p.hi^n⟩


end RoundedBox
open RoundedBox

inductive ProfileExpr where
  | var (index : Nat)
  | rat (q : ℚ)
  | add (a b : ProfileExpr)
  | sub (a b : ProfileExpr)
  | mul (a b : ProfileExpr)
  | div (a b : ProfileExpr)
  | neg (a : ProfileExpr)
  | pow (a : ProfileExpr) (n : Nat)
  | sqrt (a : ProfileExpr)


scoped instance (n : Nat) : OfNat ProfileExpr n := ⟨.rat n⟩
scoped instance : Add ProfileExpr := ⟨.add⟩
scoped instance : Sub ProfileExpr := ⟨.sub⟩
scoped instance : Mul ProfileExpr := ⟨.mul⟩
scoped instance : Div ProfileExpr := ⟨.div⟩
scoped instance : Neg ProfileExpr := ⟨.neg⟩
scoped instance : HPow ProfileExpr Nat ProfileExpr := ⟨.pow⟩

def scale : ProfileExpr := .var 0
def anchor : ProfileExpr := .var 1
def ratio : ProfileExpr := .var 2

def radical (r : ProfileExpr) := ProfileExpr.sqrt (1-scale*r)
def invDen (r : ProfileExpr) := 1/(r^2*(1-r))
def logDerivative (r : ProfileExpr) := 1/(1-r)-2/r
def invDenDerivative (r : ProfileExpr) := invDen r * logDerivative r


def curvature (r : ProfileExpr) :=
  (1+radical r)*(invDen r*(logDerivative r * logDerivative r+1/(1-r)^2+2/r^2)) -
    scale*invDenDerivative r/(radical r) - scale^2*invDen r/(4*(radical r)^3) - scale/(2*r^3)

def mixed (r : ProfileExpr) :=
  -(invDen r+r*invDenDerivative r)/(2*radical r) -
    scale*r*invDen r/(4*(radical r)^3) + 1/(4*r^2)


def grid : ℚ := 10 ^ 12

def roundBox (p : RationalBox) : RationalBox :=
  ⟨(⌊p.lo * grid⌋ : ℚ) / grid, (⌈p.hi * grid⌉ : ℚ) / grid⟩


def sqrtGrid (q : ℚ) : ℕ :=
  Nat.sqrt (Rat.floor (q * 10^18)).toNat

def sqrtCandidate (p : RationalBox) : RationalBox :=
  ⟨(sqrtGrid p.lo : ℚ) / 10^9, ((sqrtGrid p.hi + 1 : ℕ) : ℚ) / 10^9⟩

def sqrtEnclosure (p : RationalBox) : Option RationalBox :=
  let q := sqrtCandidate p
  if 0 ≤ q.lo ∧ 0 ≤ q.hi ∧ q.lo^2 ≤ p.lo ∧ p.hi ≤ q.hi^2 then some q else none


def enclosure (boxes : Nat → RationalBox) : ProfileExpr → Option RationalBox
  | .var i => some (roundBox (boxes i))
  | .rat q => some (roundBox (point q))
  | .add a b => do return roundBox (RoundedBox.add (← enclosure boxes a) (← enclosure boxes b))
  | .sub a b => do return roundBox (RoundedBox.sub (← enclosure boxes a) (← enclosure boxes b))
  | .mul a b => do return roundBox (RoundedBox.mul (← enclosure boxes a) (← enclosure boxes b))
  | .div a b => do
    let A ← enclosure boxes a
    let B ← enclosure boxes b
    if 0 < B.lo then some (roundBox (RoundedBox.div A B)) else none
  | .neg a => do return roundBox (RoundedBox.neg (← enclosure boxes a))
  | .pow a n => do
    let A ← enclosure boxes a
    if 0 ≤ A.lo then some (roundBox (RoundedBox.pow A n)) else none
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
