/- GID: D5/S3/Quantum/AURICOmega/BodyNormalRegistration
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/BodyNormalRegistration
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact homogeneous normal and meridian registration of rational arc-body rays. -/

module
prelude
public import OmegaMath.Ternion.Heap.Fidelity
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude

noncomputable section

namespace D5.S3.Quantum.AURICOmega.BodyNormalRegistration

open Omega Omega.Quaternion.Polynomial

private def four : Nat := Nat.zero.succ.succ.succ.succ

private def inputs (q : Quaternion) (rest : Values) : Values :=
  .cons q.w (.cons q.x (.cons q.y (.cons q.z rest)))

private def eval (a : Coordinates) (v : Values) : Quaternion :=
  ⟨a.w.eval v,a.x.eval v,a.y.eval v,a.z.eval v⟩

private theorem sound (a b : Coordinates) (v : Values)
    (hw : Eq a.w.normalize b.w.normalize) (hx : Eq a.x.normalize b.x.normalize)
    (hy : Eq a.y.normalize b.y.normalize) (hz : Eq a.z.normalize b.z.normalize) :
    Eq (eval a v) (eval b v) :=
  Quaternion.ext (a.w.sound b.w v hw) (a.x.sound b.x v hx)
    (a.y.sound b.y v hy) (a.z.sound b.z v hz)

/-- The Gauss normal numerator of the registered ray, when s is the
positive length of its imaginary part. -/
public def bodyNormal (s : Int) (q : Quaternion) : Quaternion :=
  ⟨s.mul (s.sub q.w), (q.w.add s).mul q.x, (q.w.add s).mul q.y, (q.w.add s).mul q.z⟩

/-- The registered meridian tangent numerator. -/
public def bodyMeridian (s : Int) (q : Quaternion) : Quaternion :=
  ⟨s.mul (q.w.add s), (q.w.sub s).mul q.x, (q.w.sub s).mul q.y, (q.w.sub s).mul q.z⟩

private def normalExpr (s : Expr) (q : Coordinates) : Coordinates :=
  ⟨s.mul (s.sub q.w), (q.w.add s).mul q.x, (q.w.add s).mul q.y, (q.w.add s).mul q.z⟩

private def meridianExpr (s : Expr) (q : Coordinates) : Coordinates :=
  ⟨s.mul (q.w.add s), (q.w.sub s).mul q.x, (q.w.sub s).mul q.y, (q.w.sub s).mul q.z⟩

/-- The squared imaginary length in the integer coordinate chart. -/
public def transverseSquare (q : Quaternion) : Int :=
  (q.x.mul q.x).add ((q.y.mul q.y).add (q.z.mul q.z))

private def imSq (q : Coordinates) : Expr :=
  (q.x.mul q.x).add ((q.y.mul q.y).add (q.z.mul q.z))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The raw normal norm defect is a multiple of the transverse norm defect. -/
public theorem body_normal_norm_defect (s : Int) (q : Quaternion) :
    Eq (((bodyNormal s q).dot (bodyNormal s q)).sub
      ((Int.two.mul (s.mul s)).mul (q.dot q)))
      (((((q.w.add s).mul (q.w.add s)).sub (Int.two.mul (s.mul s)))).mul
        ((transverseSquare q).sub (s.mul s))) :=
  let A := Coordinates.variables Nat.zero
  let S := Expr.var four
  let v := inputs q (.cons s .nil)
  let N := normalExpr S A
  let T := Expr.one.double.mul (S.mul S)
  ((N.dot N).sub (T.mul (A.dot A))).sound
    ((((A.w.add S).mul (A.w.add S)).sub T).mul ((imSq A).sub (S.mul S))) v rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The raw meridian norm has the same expected multiplier. -/
public theorem body_meridian_norm_defect (s : Int) (q : Quaternion) :
    Eq (((bodyMeridian s q).dot (bodyMeridian s q)).sub
      ((Int.two.mul (s.mul s)).mul (q.dot q)))
      (((((q.w.sub s).mul (q.w.sub s)).sub (Int.two.mul (s.mul s)))).mul
        ((transverseSquare q).sub (s.mul s))) :=
  let A := Coordinates.variables Nat.zero
  let S := Expr.var four
  let v := inputs q (.cons s .nil)
  let N := meridianExpr S A
  let T := Expr.one.double.mul (S.mul S)
  ((N.dot N).sub (T.mul (A.dot A))).sound
    ((((A.w.sub S).mul (A.w.sub S)).sub T).mul ((imSq A).sub (S.mul S))) v rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The registered normal and meridian are orthogonal exactly on the true
transverse-length locus, subject to the separate scalar factors. -/
public theorem body_normal_meridian_dot (s : Int) (q : Quaternion) :
    Eq ((bodyNormal s q).dot (bodyMeridian s q))
      (((q.w.add s).mul (q.w.sub s)).mul
        ((transverseSquare q).sub (s.mul s))) :=
  let A := Coordinates.variables Nat.zero
  let S := Expr.var four
  let v := inputs q (.cons s .nil)
  ((normalExpr S A).dot (meridianExpr S A)).sound
    (((A.w.add S).mul (A.w.sub S)).mul ((imSq A).sub (S.mul S))) v rfl

/-- Under the exact transverse registration both vectors have the same
homogeneous squared norm, and their dot vanishes. -/
public theorem body_registered_normal_meridian (s : Int) (q : Quaternion)
    (h : Eq (transverseSquare q) (s.mul s)) :
    let D := (Int.two.mul (s.mul s)).mul (q.dot q)
    And (Eq ((bodyNormal s q).dot (bodyNormal s q)) D)
      (And (Eq ((bodyMeridian s q).dot (bodyMeridian s q)) D)
        (Eq ((bodyNormal s q).dot (bodyMeridian s q)) Int.zero)) :=
  let h0 := Int.sub_eq_zero.mpr h
  let vanish := fun c : Int => (congrArg c.mul h0).trans (Int.mul_zero c)
  ⟨Int.sub_eq_zero.mp ((body_normal_norm_defect s q).trans (vanish _)),
    Int.sub_eq_zero.mp ((body_meridian_norm_defect s q).trans (vanish _)),
    (body_normal_meridian_dot s q).trans (vanish _)⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The homogeneous normal scales quadratically under a common scaling of
the projective ray and registered imaginary length. -/
public theorem body_normal_scale (k s : Int) (q : Quaternion) :
    Eq (bodyNormal (k.mul s) (Quaternion.scale k q))
      (Quaternion.scale (k.mul k) (bodyNormal s q)) :=
  let A := Coordinates.variables Nat.zero
  let S := Expr.var four
  let K := Expr.var four.succ
  let v := inputs q (.cons s (.cons k .nil))
  sound (normalExpr (K.mul S) (A.scale K)) ((normalExpr S A).scale (K.mul K)) v rfl rfl rfl rfl

private def swapRadial (s : Int) (q : Quaternion) : Quaternion :=
  ⟨s.mul s,q.w.mul q.x,q.w.mul q.y,q.w.mul q.z⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem body_normal_swap (s : Int) (q : Quaternion) :
    Eq (bodyNormal (q.w.mul s) (swapRadial s q))
      (Quaternion.scale (q.w.mul s) (bodyNormal s q).conj.neg) :=
  let A := Coordinates.variables Nat.zero
  let S := Expr.var four
  let v := inputs q (.cons s .nil)
  let T : Coordinates := ⟨S.mul S,A.w.mul A.x,A.w.mul A.y,A.w.mul A.z⟩
  let X := normalExpr S A
  let R : Coordinates := ⟨X.w.neg,X.x.neg.neg,X.y.neg.neg,X.z.neg.neg⟩
  sound (normalExpr (A.w.mul S) T) (R.scale (A.w.mul S)) v rfl rfl rfl rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem heap_reflection_coordinates (q : Quaternion) :
    Eq (Ternion.triad ⟨Int.zero,q.x,q.y,q.z⟩ q Quaternion.one)
      ⟨transverseSquare q,q.w.mul q.x,q.w.mul q.y,q.w.mul q.z⟩ :=
  let A := Coordinates.variables Nat.zero
  let v := inputs q .nil
  let I : Coordinates := ⟨Expr.zero,A.x,A.y,A.z⟩
  let R : Coordinates := ⟨imSq A,A.w.mul A.x,A.w.mul A.y,A.w.mul A.z⟩
  sound ((I.mul A.conj).mul (Coordinates.scalar Expr.one)) R v rfl rfl rfl rfl

/-- The actual meridian heap reflection has the exact ambient Gauss normal
reflection law on the transverse-length locus. -/
public theorem body_normal_reflection (s : Int) (q : Quaternion)
    (h : Eq (transverseSquare q) (s.mul s)) :
    Eq (bodyNormal (q.w.mul s) (Ternion.triad ⟨Int.zero,q.x,q.y,q.z⟩ q Quaternion.one))
      (Quaternion.scale (q.w.mul s) (bodyNormal s q).conj.neg) :=
  (congrArg (bodyNormal (q.w.mul s))
    ((heap_reflection_coordinates q).trans
      (congrArg (fun w : Int => Quaternion.mk w (q.w.mul q.x) (q.w.mul q.y) (q.w.mul q.z)) h))).trans
    (body_normal_swap s q)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The registered Gauss normal is the existing Omega heap, with exact
scalar defect before the transverse-length condition. -/
public theorem body_normal_heap_defect (s : Int) (q : Quaternion) :
    Eq (Ternion.triad ⟨s.neg,q.x,q.y,q.z⟩ q Quaternion.one)
      ((bodyNormal s q).add (Quaternion.scalar ((transverseSquare q).sub (s.mul s)))) :=
  let A := Coordinates.variables Nat.zero
  let S := Expr.var four
  let v := inputs q (.cons s .nil)
  let I : Coordinates := ⟨S.neg,A.x,A.y,A.z⟩
  let N := normalExpr S A
  let R : Coordinates := ⟨N.w.add ((imSq A).sub (S.mul S)),
    N.x.add Expr.zero,N.y.add Expr.zero,N.z.add Expr.zero⟩
  sound ((I.mul A.conj).mul (Coordinates.scalar Expr.one)) R v rfl rfl rfl rfl

/-- The actual normal numerator is exactly a state-dependent Omega triad. -/
public theorem body_normal_heap (s : Int) (q : Quaternion)
    (h : Eq (transverseSquare q) (s.mul s)) :
    Eq (Ternion.triad ⟨s.neg,q.x,q.y,q.z⟩ q Quaternion.one) (bodyNormal s q) :=
  let N := bodyNormal s q
  (body_normal_heap_defect s q).trans
    ((congrArg (fun z => N.add (Quaternion.scalar z)) (Int.sub_eq_zero.mpr h)).trans
      (Quaternion.ext (Int.add_zero N.w) (Int.add_zero N.x) (Int.add_zero N.y) (Int.add_zero N.z)))

end D5.S3.Quantum.AURICOmega.BodyNormalRegistration
