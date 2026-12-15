/- GID: D5/S3/Quantum/AURICOmega/StereographicFan
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/StereographicFan
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact homogeneous stereographic normal fan scalar and cross numerator. -/

module
prelude
public import OmegaMath.Algebra.Quaternion
public import OmegaMath.Algebra.Quaternion.Polynomial
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude

noncomputable section

namespace D5.S3.Quantum.AURICOmega.StereographicFan

open Omega Omega.Quaternion.Polynomial

public def pure (x y z : Int) : Quaternion := ⟨Int.zero,x,y,z⟩
public def cross (a b : Quaternion) : Quaternion :=
  ⟨Int.zero,(a.y.mul b.z).sub (a.z.mul b.y),
    (a.z.mul b.x).sub (a.x.mul b.z),(a.x.mul b.y).sub (a.y.mul b.x)⟩
public def tag (d : Int) (a : Quaternion) : Int := (d.mul d).add (a.dot a)
public def numerator (d : Int) (a : Quaternion) : Quaternion :=
  (Quaternion.scalar ((d.mul d).sub (a.dot a))).add (Quaternion.scale (Int.two.mul d) a)

private def cadd (a b : Coordinates) : Coordinates :=
  ⟨a.w.add b.w,a.x.add b.x,a.y.add b.y,a.z.add b.z⟩
private def crossExpr (a b : Coordinates) : Coordinates :=
  ⟨Expr.zero,(a.y.mul b.z).sub (a.z.mul b.y),
    (a.z.mul b.x).sub (a.x.mul b.z),(a.x.mul b.y).sub (a.y.mul b.x)⟩
private def tagExpr (d : Expr) (a : Coordinates) : Expr := d.sq.add (a.dot a)
private def numeratorExpr (d : Expr) (a : Coordinates) : Coordinates :=
  cadd (Coordinates.scalar (d.sq.sub (a.dot a))) (a.scale (Expr.one.double.mul d))
private def eval (a : Coordinates) (v : Values) : Quaternion :=
  ⟨a.w.eval v,a.x.eval v,a.y.eval v,a.z.eval v⟩
private theorem sound (a b : Coordinates) (v : Values)
    (hw : Eq a.w.normalize b.w.normalize) (hx : Eq a.x.normalize b.x.normalize)
    (hy : Eq a.y.normalize b.y.normalize) (hz : Eq a.z.normalize b.z.normalize) :
    Eq (eval a v) (eval b v) :=
  Quaternion.ext (a.w.sound b.w v hw) (a.x.sound b.x v hx)
    (a.y.sound b.y v hy) (a.z.sound b.z v hz)

private def n0 : Nat := Nat.zero
private def n1 : Nat := n0.succ
private def n2 : Nat := n1.succ
private def n3 : Nat := n2.succ
private def n4 : Nat := n3.succ
private def n5 : Nat := n4.succ
private def n6 : Nat := n5.succ
private def D : Expr := Expr.var n0
private def A : Coordinates := ⟨Expr.zero,Expr.var n1,Expr.var n2,Expr.var n3⟩
private def B : Coordinates := ⟨Expr.zero,Expr.var n4,Expr.var n5,Expr.var n6⟩
private def vals (d x y z p q r : Int) : Values :=
  .cons d (.cons x (.cons y (.cons z (.cons p (.cons q (.cons r .nil))))))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Stereographic numerator lies exactly on the square of its homogeneous norm tag. -/
public theorem stereographic_norm (d x y z : Int) :
    let a := pure x y z
    let p := numerator d a
    let m := tag d a
    Eq (p.dot p) (m.mul m) :=
  let p := numeratorExpr D A
  (p.dot p).sound (tagExpr D A).sq (vals d x y z Int.zero Int.zero Int.zero) rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The rational fan's scaled scalar is exactly 4d²(d²+a·b). -/
public theorem fan_scalar (d x y z p q r : Int) :
    let a := pure x y z
    let b := pure p q r
    let ma := tag d a
    let mb := tag d b
    let f := numerator d a
    let g := numerator d b
    Eq ((((ma.mul mb).add (mb.mul f.w)).add (ma.mul g.w)).add (f.dot g))
      (((Int.two.mul Int.two).mul (d.mul d)).mul ((d.mul d).add (a.dot b))) :=
  let ma := tagExpr D A
  let mb := tagExpr D B
  let f := numeratorExpr D A
  let g := numeratorExpr D B
  let lhs := (((ma.mul mb).add (mb.mul f.w)).add (ma.mul g.w)).add (f.dot g)
  let rhs := (Expr.one.double.double.mul D.sq).mul (D.sq.add (A.dot B))
  lhs.sound rhs (vals d x y z p q r) rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The same fan's imaginary cross scales by the common factor 4d². -/
public theorem fan_cross (d x y z p q r : Int) :
    let a := pure x y z
    let b := pure p q r
    Eq (cross (numerator d a) (numerator d b))
      (Quaternion.scale ((Int.two.mul Int.two).mul (d.mul d)) (cross a b)) :=
  let lhs := crossExpr (numeratorExpr D A) (numeratorExpr D B)
  let rhs := (crossExpr A B).scale (Expr.one.double.double.mul D.sq)
  sound lhs rhs (vals d x y z p q r) rfl rfl rfl rfl

end D5.S3.Quantum.AURICOmega.StereographicFan
