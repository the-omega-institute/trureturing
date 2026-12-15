/- GID: D5/S3/Quantum/AURICOmega/TetrahedralSquarePreparation
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/TetrahedralSquarePreparation
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact common shell and six signed products of a four-point tetrahedral probability square. -/

module
prelude
public import OmegaMath.Algebra.Quaternion
public import OmegaMath.Algebra.Quaternion.Polynomial
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude

noncomputable section

namespace D5.S3.Quantum.AURICOmega.TetrahedralSquarePreparation

open Omega Omega.Quaternion.Polynomial

public def point0 (u v : Int) : Quaternion := ⟨u,v,v,v⟩
public def point1 (u v : Int) : Quaternion := ⟨u,v,v.neg,v.neg⟩
public def point2 (u v : Int) : Quaternion := ⟨u,v.neg,v,v.neg⟩
public def point3 (u v : Int) : Quaternion := ⟨u,v.neg,v.neg,v⟩

public def commonNorm (u v : Int) : Int :=
  (((u.mul u).add (v.mul v)).add (v.mul v)).add (v.mul v)

public def commonDot (u v : Int) : Int := (u.mul u).sub (v.mul v)

private def e0 (u v : Expr) : Coordinates := ⟨u,v,v,v⟩
private def e1 (u v : Expr) : Coordinates := ⟨u,v,v.neg,v.neg⟩
private def e2 (u v : Expr) : Coordinates := ⟨u,v.neg,v,v.neg⟩
private def e3 (u v : Expr) : Coordinates := ⟨u,v.neg,v.neg,v⟩
private def U : Expr := Expr.var Nat.zero
private def V : Expr := Expr.var Nat.one
private def data (u v : Int) : Values := .cons u (.cons v .nil)
private def normExpr : Expr := ((U.sq.add V.sq).add V.sq).add V.sq
private def dotExpr : Expr := U.sq.sub V.sq

private def eval (a : Coordinates) (values : Values) : Quaternion :=
  ⟨a.w.eval values,a.x.eval values,a.y.eval values,a.z.eval values⟩

private theorem sound (a b : Coordinates) (values : Values)
    (hw : Eq a.w.normalize b.w.normalize) (hx : Eq a.x.normalize b.x.normalize)
    (hy : Eq a.y.normalize b.y.normalize) (hz : Eq a.z.normalize b.z.normalize) :
    Eq (eval a values) (eval b values) :=
  Quaternion.ext (a.w.sound b.w values hw) (a.x.sound b.x values hx)
    (a.y.sound b.y values hy) (a.z.sound b.z values hz)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- All four registered preparation numerators have one common norm shell. -/
public theorem four_common_norms (u v : Int) :
    let d := commonNorm u v
    And (Eq ((point0 u v).dot (point0 u v)) d)
      (And (Eq ((point1 u v).dot (point1 u v)) d)
        (And (Eq ((point2 u v).dot (point2 u v)) d)
          (Eq ((point3 u v).dot (point3 u v)) d))) :=
  let A := e0 U V
  let B := e1 U V
  let C := e2 U V
  let D := e3 U V
  let xs := data u v
  ⟨(A.dot A).sound normExpr xs rfl,
    (B.dot B).sound normExpr xs rfl,
    (C.dot C).sound normExpr xs rfl,
    (D.dot D).sound normExpr xs rfl⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The six pairs of distinct indices have a common signed scalar overlap. -/
public theorem six_common_dots (u v : Int) :
    let d := commonDot u v
    let a := point0 u v
    let b := point1 u v
    let c := point2 u v
    let e := point3 u v
    And (Eq (a.dot b) d) (And (Eq (a.dot c) d)
      (And (Eq (a.dot e) d) (And (Eq (b.dot c) d)
        (And (Eq (b.dot e) d) (Eq (c.dot e) d))))) :=
  let A := e0 U V
  let B := e1 U V
  let C := e2 U V
  let D := e3 U V
  let xs := data u v
  ⟨(A.dot B).sound dotExpr xs rfl,
    (A.dot C).sound dotExpr xs rfl,
    (A.dot D).sound dotExpr xs rfl,
    (B.dot C).sound dotExpr xs rfl,
    (B.dot D).sound dotExpr xs rfl,
    (C.dot D).sound dotExpr xs rfl⟩

public def plusCoordinate (u v : Int) : Int :=
  ((u.mul v).add (u.mul v)).add ((v.mul v).add (v.mul v))

public def minusCoordinate (u v : Int) : Int :=
  ((u.mul v).add (u.mul v)).sub ((v.mul v).add (v.mul v))

private def plusExpr : Expr := (U.mul V).double.add V.sq.double
private def minusExpr : Expr := (U.mul V).double.sub V.sq.double

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Ordered positive square products have a common scalar, a designated zero axis coordinate,
and the two exact signed bilateral coordinate combinations 2uv ± 2v². -/
public theorem six_ordered_products (u v : Int) :
    let d := commonDot u v
    let p := plusCoordinate u v
    let m := minusCoordinate u v
    let A := point0 u v
    let B := point1 u v
    let C := point2 u v
    let D := point3 u v
    And (Eq (A.mul B.conj) ⟨d,Int.zero,m,p⟩)
      (And (Eq (A.mul C.conj) ⟨d,p,Int.zero,m⟩)
        (And (Eq (A.mul D.conj) ⟨d,m,p,Int.zero⟩)
          (And (Eq (B.mul C.conj) ⟨d,m,p.neg,Int.zero⟩)
            (And (Eq (B.mul D.conj) ⟨d,p,Int.zero,m.neg⟩)
              (Eq (C.mul D.conj) ⟨d,Int.zero,m,p.neg⟩))))) :=
  let A := e0 U V
  let B := e1 U V
  let C := e2 U V
  let D := e3 U V
  let xs := data u v
  let d := dotExpr
  let p := plusExpr
  let m := minusExpr
  ⟨sound (A.mul B.conj) ⟨d,Expr.zero,m,p⟩ xs rfl rfl rfl rfl,
    sound (A.mul C.conj) ⟨d,p,Expr.zero,m⟩ xs rfl rfl rfl rfl,
    sound (A.mul D.conj) ⟨d,m,p,Expr.zero⟩ xs rfl rfl rfl rfl,
    sound (B.mul C.conj) ⟨d,m,p.neg,Expr.zero⟩ xs rfl rfl rfl rfl,
    sound (B.mul D.conj) ⟨d,p,Expr.zero,m.neg⟩ xs rfl rfl rfl rfl,
    sound (C.mul D.conj) ⟨d,Expr.zero,m,p.neg⟩ xs rfl rfl rfl rfl⟩

private def cadd (a b : Coordinates) : Coordinates :=
  ⟨a.w.add b.w,a.x.add b.x,a.y.add b.y,a.z.add b.z⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The four imaginary numerator components sum to zero exactly. -/
public theorem preparation_sum (u v : Int) :
    Eq ((((point0 u v).add (point1 u v)).add (point2 u v)).add (point3 u v))
      (Quaternion.scalar (((u.add u).add u).add u)) :=
  let A := e0 U V
  let B := e1 U V
  let C := e2 U V
  let D := e3 U V
  sound (cadd (cadd (cadd A B) C) D)
    (Coordinates.scalar (((U.add U).add U).add U)) (data u v) rfl rfl rfl rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- This product numerator has the exact squared norm of the common shell. -/
public theorem product_norm_formula (u v : Int) :
    let d := commonDot u v
    let p := plusCoordinate u v
    let m := minusCoordinate u v
    let n := commonNorm u v
    Eq (((d.mul d).add (p.mul p)).add (m.mul m)) (n.mul n) :=
  ((dotExpr.sq.add plusExpr.sq).add minusExpr.sq).sound normExpr.sq (data u v) rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The common shell and overlap clear the exact tetrahedral field constraint. -/
public theorem preparation_field_square (u v : Int) :
    let n := commonNorm u v
    let c := commonDot u v
    let four := Int.two.mul Int.two
    let sixteen := four.mul four
    Eq ((n.sub c).mul (n.add ((c.add c).add c)))
      (sixteen.mul ((u.mul v).mul (u.mul v))) :=
  let n := normExpr
  let c := dotExpr
  let four := Expr.one.double.double
  let sixteen := four.mul four
  ((n.sub c).mul (n.add ((c.add c).add c))).sound
    (sixteen.mul (U.mul V).sq) (data u v) rfl

end D5.S3.Quantum.AURICOmega.TetrahedralSquarePreparation
