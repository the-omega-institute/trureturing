/- GID: D5/S3/Quantum/AURICOmega/BodyNormalRotor
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/BodyNormalRotor
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact bilateral rational normal-pair transport and tangent registration. -/

module
prelude
public import OmegaMath.Algebra.Quaternion
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude

noncomputable section

namespace D5.S3.Quantum.AURICOmega.BodyNormalRotor

open Omega Omega.Quaternion.Polynomial

private def four : Nat := Nat.zero.succ.succ.succ.succ

private def inputs (q : Quaternion) (rest : Values) : Values :=
  .cons q.w (.cons q.x (.cons q.y (.cons q.z rest)))

private def cadd (a b : Coordinates) : Coordinates :=
  ⟨a.w.add b.w,a.x.add b.x,a.y.add b.y,a.z.add b.z⟩

private def eval (a : Coordinates) (v : Values) : Quaternion :=
  ⟨a.w.eval v,a.x.eval v,a.y.eval v,a.z.eval v⟩

private theorem sound (a b : Coordinates) (v : Values)
    (hw : Eq a.w.normalize b.w.normalize) (hx : Eq a.x.normalize b.x.normalize)
    (hy : Eq a.y.normalize b.y.normalize) (hz : Eq a.z.normalize b.z.normalize) :
    Eq (eval a v) (eval b v) :=
  Quaternion.ext (a.w.sound b.w v hw) (a.x.sound b.x v hx)
    (a.y.sound b.y v hy) (a.z.sound b.z v hz)

public def leftRotor (n p : Quaternion) : Quaternion :=
  (Quaternion.scalar (n.dot n)).add (p.mul n.conj)

public def rightRotor (n p : Quaternion) : Quaternion :=
  (Quaternion.scalar (n.dot n)).add (n.conj.mul p)

public def rotorNumerator (n p q : Quaternion) : Quaternion :=
  ((leftRotor n p).mul q).mul (rightRotor n p)

public def rotorDenominator (n p : Quaternion) : Int :=
  let s := n.dot n
  s.mul ((s.add (Int.two.mul (n.dot p))).add (p.dot p))

private def leftExpr (n p : Coordinates) : Coordinates :=
  cadd (Coordinates.scalar (n.dot n)) (p.mul n.conj)

private def rightExpr (n p : Coordinates) : Coordinates :=
  cadd (Coordinates.scalar (n.dot n)) (n.conj.mul p)

private def denomExpr (n p : Coordinates) : Expr :=
  let s := n.dot n
  s.mul ((s.add (Expr.one.double.mul (n.dot p))).add (p.dot p))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Both factors have the same squared norm, including unequal input norms. -/
public theorem rotor_factor_norms (n p : Quaternion) :
    And (Eq ((leftRotor n p).dot (leftRotor n p)) (rotorDenominator n p))
      (Eq ((rightRotor n p).dot (rightRotor n p)) (rotorDenominator n p)) :=
  let A := Coordinates.variables Nat.zero
  let B := Coordinates.variables four
  let v := inputs n (inputs p .nil)
  let L := leftExpr A B
  let R := rightExpr A B
  ⟨(L.dot L).sound (denomExpr A B) v rfl,
    (R.dot R).sound (denomExpr A B) v rfl⟩

/-- The normalized map is an exact isometry whenever the denominator is nonzero. -/
public theorem rotor_dot (n p q r : Quaternion) :
    Eq ((rotorNumerator n p q).dot (rotorNumerator n p r))
      (((rotorDenominator n p).mul (rotorDenominator n p)).mul (q.dot r)) :=
  let A := leftRotor n p
  let B := rightRotor n p
  let D := rotorDenominator n p
  let h := rotor_factor_norms n p
  (Quaternion.dot_mul_right B (A.mul q) (A.mul r)).trans
    ((congrArg (B.dot B).mul (Quaternion.dot_mul_left A q r)).trans
      ((Eq.map₂ Int.mul h.right (congrArg (fun x => x.mul (q.dot r)) h.left)).trans
        (Int.mul_assoc D D (q.dot r)).symm))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The homogeneous normal registration defect vanishes for equal norms. -/
public theorem rotor_normal_defect (n p : Quaternion) :
    Eq (rotorNumerator n p n)
      ((Quaternion.scale (rotorDenominator n p) p).add
        (Quaternion.scale ((n.dot n).mul ((n.dot n).sub (p.dot p))) (n.add p))) :=
  let A := Coordinates.variables Nat.zero
  let B := Coordinates.variables four
  let v := inputs n (inputs p .nil)
  let s := A.dot A
  let t := B.dot B
  let lhs := ((leftExpr A B).mul A).mul (rightExpr A B)
  let rhs := cadd (B.scale (denomExpr A B)) ((cadd A B).scale (s.mul (s.sub t)))
  sound lhs rhs v rfl rfl rfl rfl

/-- Equal squared normal lengths imply exact homogeneous endpoint registration. -/
public theorem rotor_normal (n p : Quaternion) (h : Eq (n.dot n) (p.dot p)) :
    Eq (rotorNumerator n p n) (Quaternion.scale (rotorDenominator n p) p) :=
  (rotor_normal_defect n p).trans
    ((congrArg (fun k => (Quaternion.scale (rotorDenominator n p) p).add
        (Quaternion.scale k (n.add p)))
      ((congrArg (n.dot n).mul (Int.sub_eq_zero.mpr h)).trans (Int.mul_zero (n.dot n)))).trans
      (Quaternion.ext
        ((congrArg ((Quaternion.scale (rotorDenominator n p) p).w).add (Int.zero_mul (n.add p).w)).trans (Int.add_zero _))
        ((congrArg ((Quaternion.scale (rotorDenominator n p) p).x).add (Int.zero_mul (n.add p).x)).trans (Int.add_zero _))
        ((congrArg ((Quaternion.scale (rotorDenominator n p) p).y).add (Int.zero_mul (n.add p).y)).trans (Int.add_zero _))
        ((congrArg ((Quaternion.scale (rotorDenominator n p) p).z).add (Int.zero_mul (n.add p).z)).trans (Int.add_zero _))))

/-- The registered tangent hyperplane is transported exactly. -/
public theorem rotor_tangent_dot (n p q : Quaternion) (h : Eq (n.dot n) (p.dot p))
    (hD : Not (Eq (rotorDenominator n p) Int.zero)) :
    Eq (p.dot (rotorNumerator n p q)) ((rotorDenominator n p).mul (n.dot q)) :=
  let D := rotorDenominator n p
  let Q := rotorNumerator n p q
  Int.eq_of_mul_eq_mul_left hD ((Quaternion.dot_scale D p Q).symm.trans
    ((congrArg (fun z => z.dot Q) (rotor_normal n p h)).symm.trans
      ((rotor_dot n p n q).trans (Int.mul_assoc D D (n.dot q)))))

public def bodyReflect (q : Quaternion) : Quaternion := q.conj.neg

private def reflectedExpr (q : Coordinates) : Coordinates :=
  ⟨q.w.neg,q.x.neg.neg,q.y.neg.neg,q.z.neg.neg⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem reversed_factor (n p : Quaternion) :
    And (Eq (leftRotor (bodyReflect n) (bodyReflect p)) (rightRotor n p).conj)
      (Eq (rightRotor (bodyReflect n) (bodyReflect p)) (leftRotor n p).conj) :=
  let A := Coordinates.variables Nat.zero
  let B := Coordinates.variables four
  let v := inputs n (inputs p .nil)
  ⟨sound (leftExpr (reflectedExpr A) (reflectedExpr B)) (rightExpr A B).conj v rfl rfl rfl rfl,
    sound (rightExpr (reflectedExpr A) (reflectedExpr B)) (leftExpr A B).conj v rfl rfl rfl rfl⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem reflect_bilateral (a b q : Quaternion) :
    Eq ((b.conj.mul (bodyReflect q)).mul a.conj) (bodyReflect ((a.mul q).mul b)) :=
  let A := Coordinates.variables Nat.zero
  let B := Coordinates.variables four
  let Q := Coordinates.variables (four.add four)
  let v := inputs a (inputs b (inputs q .nil))
  sound ((B.conj.mul (reflectedExpr Q)).mul A.conj)
    (reflectedExpr ((A.mul Q).mul B)) v rfl rfl rfl rfl

/-- Actual ambient past-future reflection intertwines the bilateral transport. -/
public theorem rotor_reflection (n p q : Quaternion) :
    Eq (rotorNumerator (bodyReflect n) (bodyReflect p) (bodyReflect q))
      (bodyReflect (rotorNumerator n p q)) :=
  let h := reversed_factor n p
  (Eq.map₂ Quaternion.mul (congrArg (fun z : Quaternion => z.mul (bodyReflect q)) h.left) h.right).trans
    (reflect_bilateral (leftRotor n p) (rightRotor n p) q)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Reflection also preserves the exact rational denominator. -/
public theorem rotor_reflection_denominator (n p : Quaternion) :
    Eq (rotorDenominator (bodyReflect n) (bodyReflect p)) (rotorDenominator n p) :=
  let A := Coordinates.variables Nat.zero
  let B := Coordinates.variables four
  let v := inputs n (inputs p .nil)
  (denomExpr (reflectedExpr A) (reflectedExpr B)).sound (denomExpr A B) v rfl

/-- The homogeneous orthogonal projection of a onto the tangent hyperplane at b. -/
public def normalTangent (b a : Quaternion) : Quaternion :=
  (Quaternion.scale (b.dot b) a).sub (Quaternion.scale (a.dot b) b)

private def cneg (a : Coordinates) : Coordinates :=
  ⟨a.w.neg,a.x.neg,a.y.neg,a.z.neg⟩

private def tangentExpr (b a : Coordinates) : Coordinates :=
  cadd (a.scale (b.dot b)) (cneg (b.scale (a.dot b)))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- A right join of normal arcs is the exact cross-product equality of their
endpoint inner products. This identity holds before any norm normalization. -/
public theorem normal_tangent_dot_formula (a b c : Quaternion) :
    let s := b.dot b
    Eq ((normalTangent b a).dot (normalTangent b c))
      (s.mul ((s.mul (a.dot c)).sub ((a.dot b).mul (b.dot c)))) :=
  let A := Coordinates.variables Nat.zero
  let B := Coordinates.variables four
  let C := Coordinates.variables (four.add four)
  let s := B.dot B
  let v := inputs a (inputs b (inputs c .nil))
  ((tangentExpr B A).dot (tangentExpr B C)).sound
    (s.mul ((s.mul (A.dot C)).sub ((A.dot B).mul (B.dot C)))) v rfl

/-- For a nonzero squared normal, the projected tangent directions are
orthogonal exactly when the normalized endpoint inner product is multiplicative. -/
public theorem normal_right_join_iff (a b c : Quaternion) (hb : Not (Eq (b.dot b) Int.zero)) :
    Iff (Eq ((normalTangent b a).dot (normalTangent b c)) Int.zero)
      (Eq ((b.dot b).mul (a.dot c)) ((a.dot b).mul (b.dot c))) :=
  let S := b.dot b
  Iff.intro
    (fun h =>
      Int.sub_eq_zero.mp (Int.eq_of_mul_eq_mul_left hb
        (((normal_tangent_dot_formula a b c).symm.trans h).trans (Int.mul_zero S).symm)))
    (fun h =>
      (normal_tangent_dot_formula a b c).trans
        ((congrArg S.mul (Int.sub_eq_zero.mpr h)).trans (Int.mul_zero S)))

end D5.S3.Quantum.AURICOmega.BodyNormalRotor
