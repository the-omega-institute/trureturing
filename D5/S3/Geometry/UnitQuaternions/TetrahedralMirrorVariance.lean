/- GID: D5/S3/Geometry/UnitQuaternions/TetrahedralMirrorVariance
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/TetrahedralMirrorVariance
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Twelve cyclic signed preparations have a sharp reflected-mount variance polynomial. -/

module
prelude
public import OmegaMath.Algebra.Quaternion.Polynomial
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude

noncomputable section
@[expose] public section
namespace D5.S3.Geometry.UnitQuaternions.TetrahedralMirrorVariance
open Omega
open Quaternion.Polynomial
abbrev E := Expr
def axisX := Expr.var Nat.zero
def axisY := Expr.var Nat.zero.succ
def axisZ := Expr.var Nat.zero.succ.succ
def mountX := Expr.var Nat.zero.succ.succ.succ
def mountY := Expr.var Nat.zero.succ.succ.succ.succ
def mountZ := Expr.var Nat.zero.succ.succ.succ.succ.succ
/-- Sum over identity and the three even coordinate sign changes. -/
def four (f : E → E) (x y z : E) : E :=
  (f ((x.add y).add z)).add ((f ((x.sub y).sub z)).add
    ((f ((x.neg.add y).sub z)).add (f ((x.neg.sub y).add z))))
/-- Sum all twelve prepared readouts by combining the three cyclic shifts. -/
def orbit (f : E → E) (a b c x y z : E) : E :=
  (four f (a.mul x) (b.mul y) (c.mul z)).add
    ((four f (a.mul y) (b.mul z) (c.mul x)).add (four f (a.mul z) (b.mul x) (c.mul y)))
/-- Difference of the two orbit sums after exchanging the first mount coordinates. -/
def diff (f : E → E) := (orbit f axisX axisY axisZ mountX mountY mountZ).sub
  (orbit f axisX axisY axisZ mountY mountX mountZ)
def vand (u v w : E) := ((u.sq.sub v.sq).mul (u.sq.sub w.sq)).mul (v.sq.sub w.sq)
def ds := (vand axisX axisY axisZ).mul (vand mountX mountY mountZ)
def sq6 (u : E) := (u.sq.mul u).sq
def sq8 (u : E) := u.sq.sq.sq
def two := Expr.one.double
def fourE := two.double
def seven := (fourE.add two).add Expr.one
def fifteen := (seven.double).add Expr.one

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem coeffSix : Eq (diff sq6).normalize (((fifteen.mul fourE).mul ds).normalize) := rfl
def norm (u v w : E) := (u.sq.add v.sq).add w.sq
def norms := (norm axisX axisY axisZ).mul (norm mountX mountY mountZ)
def oneTwelve := seven.double.double.double.double
set_option maxRecDepth 4096 in
set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem coeffEight :
    Eq (diff sq8).normalize (((oneTwelve.mul norms).mul ds).normalize) := rfl

def bias := Expr.var Nat.zero.succ.succ.succ.succ.succ.succ
def gain := Expr.var Nat.zero.succ.succ.succ.succ.succ.succ.succ
def offset := Expr.var Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ
/-- A cleared loss K−(B+C p²)² at the signed overlap p. -/
def meter (p : E) := offset.sub ((bias.add (gain.mul p.sq)).sq)
def twoForty := fifteen.double.double.double.double
def differenceLaw := ((gain.sq.mul gain).mul ((twoForty.mul bias).add
  ((oneTwelve.mul gain).mul norms))).mul ds
set_option maxRecDepth 8192 in
set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem meanPreserved : Eq (diff meter).normalize Expr.zero.normalize := rfl
set_option maxRecDepth 8192 in
set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem variancePolynomial :
    Eq (diff (fun p => (meter p).sq)).normalize differenceLaw.normalize := rfl


def three := two.add Expr.one
def twelve := three.double.double
def twentySeven := (seven.double.double).sub Expr.one
def oneOhEight := twentySeven.double.double
def p5 (u : E) := u.sq.sq.mul u
def geomSix (u v : E) :=
  (p5 u).add (((u.sq.sq).mul v).add ((((u.sq.mul u).mul v.sq)).add
    ((u.sq.mul (v.sq.mul v)).add ((u.mul v.sq.sq).add (p5 v)))))

/-- Here a,b are the two largest squared coordinates minus the smallest c.
The difference product is (a-b)ab and the squared norm is a+b+3c. -/
def sharpSlack :=
  let a := axisX
  let b := axisY
  let c := axisZ
  let h := (a.add b).add (three.mul c)
  fourE.mul ((sq6 h).sub (oneOhEight.mul (((a.sub b).mul (a.mul b)).sq)))

def positiveSlack :=
  let a := axisX
  let b := axisY
  let c := axisZ
  let s := a.add b
  let h := s.add (three.mul c)
  (((s.sq.sub (three.mul (a.sub b).sq)).sq).mul
    (s.sq.add (twelve.mul (a.mul b)))).add ((twelve.mul c).mul (geomSix h s))

set_option maxRecDepth 4096 in
set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem sharpDirectionCertificate :
    Eq sharpSlack.normalize positiveSlack.normalize := rfl
/-- The measurable orbit sums and the polynomial certificate for the sharp direction bound. -/
inductive Channel where
  | sixth
  | eighth
  | meanLoss
  | squaredLoss
  | directionalSlack

def readout (s : Channel) : Normal :=
  match s with
  | .sixth => (diff sq6).normalize
  | .eighth => (diff sq8).normalize
  | .meanLoss => (diff meter).normalize
  | .squaredLoss => (diff (fun p => (meter p).sq)).normalize
  | .directionalSlack => sharpSlack.normalize

def prediction (s : Channel) : Normal :=
  match s with
  | .sixth => ((fifteen.mul fourE).mul ds).normalize
  | .eighth => ((oneTwelve.mul norms).mul ds).normalize
  | .meanLoss => Expr.zero.normalize
  | .squaredLoss => differenceLaw.normalize
  | .directionalSlack => positiveSlack.normalize

/-- Coefficientwise agreement in the integer polynomial normal form. -/
def Agrees (s : Channel) (observed : Normal) := Eq observed (prediction s)

/-- The twelve controls detect the reflected mount through the two alternating overlap
moments and the squared loss. The remaining channel gives a sum of nonnegative
terms for the directional slack when the squared coordinates are ordered. -/
public theorem mirror_variance_law (s : Channel) : Agrees s (readout s) :=
  Channel.rec (motive := fun c => Agrees c (readout c))
    coeffSix coeffEight meanPreserved variancePolynomial sharpDirectionCertificate s

end D5.S3.Geometry.UnitQuaternions.TetrahedralMirrorVariance
