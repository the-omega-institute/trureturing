/- GID: D5/S3/Quantum/AURICOmega/NativeSeedTwoScale
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/NativeSeedTwoScale
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact close and intermediate signed deficiencies in a drifting native quaternion seed. -/

module
prelude
public import OmegaMath.Algebra.Quaternion
public import OmegaMath.Algebra.Quaternion.Polynomial
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude

noncomputable section

namespace D5.S3.Quantum.AURICOmega.NativeSeedTwoScale

open Omega Omega.Quaternion.Polynomial

/-- Seed and its two exact conjugation images. -/
public def seed (u v w : Int) : Quaternion := ⟨u,v,v,v.add w⟩
public def cyclic (u v w : Int) : Quaternion := ⟨u,v.add w,v,v⟩
public def flipped (u v w : Int) : Quaternion := ⟨u,v.neg,v.neg,v.add w⟩
public def shell (u v w : Int) : Int :=
  (((u.mul u).add (v.mul v)).add (v.mul v)).add ((v.add w).mul (v.add w))

private def U := Expr.var Nat.zero
private def V := Expr.var Nat.one
private def W := Expr.var Nat.one.succ
private def inputs (u v w : Int) : Values := .cons u (.cons v (.cons w .nil))
private def P : Coordinates := ⟨U,V,V,V.add W⟩
private def C : Coordinates := ⟨U,V.add W,V,V⟩
private def F : Coordinates := ⟨U,V.neg,V.neg,V.add W⟩
private def N : Expr := ((U.sq.add V.sq).add V.sq).add (V.add W).sq
private def four : Expr := Expr.one.double.double

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- All three exact signed orbit numerator points have the same squared integer norm. -/
public theorem seed_shells (u v w : Int) :
    let n := shell u v w
    And (Eq ((seed u v w).dot (seed u v w)) n)
      (And (Eq ((cyclic u v w).dot (cyclic u v w)) n)
        (Eq ((flipped u v w).dot (flipped u v w)) n)) :=
  let values := inputs u v w
  ⟨(P.dot P).sound N values rfl,
    (C.dot C).sound N values rfl,
    (F.dot F).sound N values rfl⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The common shell minus the cyclic pair dot product is w². -/
public theorem cyclic_deficiency (u v w : Int) :
    Eq ((shell u v w).sub ((seed u v w).dot (cyclic u v w))) (w.mul w) :=
  (N.sub (P.dot C)).sound W.sq (inputs u v w) rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The common shell minus the even-sign-flipped pair dot product is 4v². -/
public theorem even_flip_deficiency (u v w : Int) :
    Eq ((shell u v w).sub ((seed u v w).dot (flipped u v w)))
      ((Int.two.mul Int.two).mul (v.mul v)) :=
  (N.sub (P.dot F)).sound (four.mul V.sq) (inputs u v w) rfl

private def eval (a : Coordinates) (values : Values) : Quaternion :=
  ⟨a.w.eval values,a.x.eval values,a.y.eval values,a.z.eval values⟩
private theorem sound (a b : Coordinates) (values : Values)
    (hw : Eq a.w.normalize b.w.normalize) (hx : Eq a.x.normalize b.x.normalize)
    (hy : Eq a.y.normalize b.y.normalize) (hz : Eq a.z.normalize b.z.normalize) :
    Eq (eval a values) (eval b values) :=
  Quaternion.ext (a.w.sound b.w values hw) (a.x.sound b.x values hx)
    (a.y.sound b.y values hy) (a.z.sound b.z values hz)

public def h : Quaternion := ⟨Int.one,Int.one,Int.one,Int.one⟩
public def k : Quaternion := ⟨Int.zero,Int.zero,Int.zero,Int.one⟩
private def H : Coordinates := ⟨Expr.one,Expr.one,Expr.one,Expr.one⟩
private def K : Coordinates := ⟨Expr.zero,Expr.zero,Expr.zero,Expr.one⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The two existing Hurwitz conjugations implement the close cyclic and intermediate sign images. -/
public theorem exact_conjugation_images (u v w : Int) :
    And (Eq ((h.mul (seed u v w)).mul h.conj)
      (Quaternion.scale (Int.two.mul Int.two) (cyclic u v w)))
      (Eq ((k.mul (seed u v w)).mul k.conj) (flipped u v w)) :=
  let values := inputs u v w
  ⟨sound ((H.mul P).mul H.conj) (C.scale four) values rfl rfl rfl rfl,
    sound ((K.mul P).mul K.conj) F values rfl rfl rfl rfl⟩

end D5.S3.Quantum.AURICOmega.NativeSeedTwoScale
