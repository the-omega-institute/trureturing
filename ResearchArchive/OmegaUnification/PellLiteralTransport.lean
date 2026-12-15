/- GID: D5/S3/Quantum/AURICOmega/PellLiteralTransport
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/PellLiteralTransport
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact homogeneous rotor identities of the canonical integer Pell prefix paths. -/

module
prelude
public import OmegaMath.Algebra.Quaternion
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude

noncomputable section

namespace D5.S3.Quantum.AURICOmega.PellLiteralTransport

open Omega Omega.Quaternion.Polynomial

public def arcNumerator (n : Int) (x y : Quaternion) : Quaternion :=
  (Quaternion.scalar n).add (x.conj.mul y)

private def coordinatesAdd (a b : Coordinates) : Coordinates :=
  ⟨a.w.add b.w, a.x.add b.x, a.y.add b.y, a.z.add b.z⟩

private def arc (n : Expr) (x y : Coordinates) : Coordinates :=
  coordinatesAdd (Coordinates.scalar n) (x.conj.mul y)

private def eval (p : Coordinates) (v : Values) : Quaternion :=
  ⟨p.w.eval v, p.x.eval v, p.y.eval v, p.z.eval v⟩

private theorem sound (p q : Coordinates) (v : Values)
    (hw : Eq p.w.normalize q.w.normalize) (hx : Eq p.x.normalize q.x.normalize)
    (hy : Eq p.y.normalize q.y.normalize) (hz : Eq p.z.normalize q.z.normalize) :
    Eq (eval p v) (eval q v) :=
  Quaternion.ext (p.w.sound q.w v hw) (p.x.sound q.x v hx)
    (p.y.sound q.y v hy) (p.z.sound q.z v hz)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The first three literal prefix arcs of the folded word have exactly the
homogeneous rotor of the first prefix arc of the direct word, up to a scalar. -/
public theorem pell_prefix_rotor_identity (t : Int) :
    let n := Int.one.add (Int.two.mul (Int.square t))
    let x : Quaternion := ⟨Int.zero, Int.one, t, t⟩
    let y : Quaternion := ⟨Int.one, Int.zero, t, t⟩
    let a : Quaternion := ⟨Int.zero, t, t, Int.one⟩
    let b : Quaternion := ⟨t, Int.zero, t, Int.one⟩
    let u := (Int.square t).add (Int.two.mul t)
    let factor := (Int.two.mul n).mul (n.add u)
    Eq (((arcNumerator n x a).mul (arcNumerator n a y)).mul (arcNumerator n y b))
      (Quaternion.scale factor (arcNumerator n x b)) :=
  let T := Expr.var Nat.zero
  let N := Expr.one.add (Expr.one.double.mul T.sq)
  let X : Coordinates := ⟨.zero, .one, T, T⟩
  let Y : Coordinates := ⟨.one, .zero, T, T⟩
  let A : Coordinates := ⟨.zero, T, T, .one⟩
  let B : Coordinates := ⟨T, .zero, T, .one⟩
  let U := T.sq.add (Expr.one.double.mul T)
  let factor := (Expr.one.double.mul N).mul (N.add U)
  let lhs := ((arc N X A).mul (arc N A Y)).mul (arc N Y B)
  let rhs := (arc N X B).scale factor
  sound lhs rhs (.cons t .nil) rfl rfl rfl rfl

/-- Completing both paths with the last direct-word prefix gives proportional
literal transport numerators on every Pell witness. -/
public theorem pell_literal_rotor_identity (t : Int) :
    let n := Int.one.add (Int.two.mul (Int.square t))
    let x : Quaternion := ⟨Int.zero, Int.one, t, t⟩
    let y : Quaternion := ⟨Int.one, Int.zero, t, t⟩
    let z : Quaternion := ⟨Int.zero, Int.one.neg, t, t⟩
    let a : Quaternion := ⟨Int.zero, t, t, Int.one⟩
    let b : Quaternion := ⟨t, Int.zero, t, Int.one⟩
    let u := (Int.square t).add (Int.two.mul t)
    let factor := (Int.two.mul n).mul (n.add u)
    Eq ((((arcNumerator n x a).mul (arcNumerator n a y)).mul (arcNumerator n y b)).mul (arcNumerator n b z))
      (Quaternion.scale factor ((arcNumerator n x b).mul (arcNumerator n b z))) :=
  let n := Int.one.add (Int.two.mul (Int.square t))
  let x : Quaternion := ⟨Int.zero, Int.one, t, t⟩
  let z : Quaternion := ⟨Int.zero, Int.one.neg, t, t⟩
  let b : Quaternion := ⟨t, Int.zero, t, Int.one⟩
  let u := (Int.square t).add (Int.two.mul t)
  let factor := (Int.two.mul n).mul (n.add u)
  (congrArg (fun p : Quaternion => p.mul (arcNumerator n b z)) (pell_prefix_rotor_identity t)).trans
    (Quaternion.scale_mul_left factor (arcNumerator n x b) (arcNumerator n b z))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Direct, whole-word folded, and literal direct arcs have the displayed
homogeneous rotor representatives, with all factors cleared over integers. -/
public theorem pell_three_rotor_representatives (t : Int) :
    let n := Int.one.add (Int.two.mul (Int.square t))
    let x : Quaternion := ⟨Int.zero, Int.one, t, t⟩
    let y : Quaternion := ⟨Int.one, Int.zero, t, t⟩
    let z : Quaternion := ⟨Int.zero, Int.one.neg, t, t⟩
    let b : Quaternion := ⟨t, Int.zero, t, Int.one⟩
    let two := Int.two
    let four := two.mul two
    let three := two.add Int.one
    let rD : Quaternion := ⟨two.mul t, Int.zero, Int.one, Int.one.neg⟩
    let rW : Quaternion := ⟨four.mul (Int.square t), Int.one.neg, two.mul t, (two.mul t).neg⟩
    let rP : Quaternion := ⟨t.mul ((three.mul t).add Int.one), t.neg, t.add Int.one, (two.mul t).neg⟩
    And (Eq (arcNumerator n x z) (Quaternion.scale (two.mul t) rD))
      (And (Eq ((arcNumerator n x y).mul (arcNumerator n y z)) (Quaternion.scale (two.mul n) rW))
        (Eq ((arcNumerator n x b).mul (arcNumerator n b z)) (Quaternion.scale (two.mul n) rP))) :=
  let T := Expr.var Nat.zero
  let Two := Expr.one.double
  let Four := Two.mul Two
  let Three := Two.add Expr.one
  let N := Expr.one.add (Two.mul T.sq)
  let X : Coordinates := ⟨.zero, .one, T, T⟩
  let Y : Coordinates := ⟨.one, .zero, T, T⟩
  let Z : Coordinates := ⟨.zero, .neg .one, T, T⟩
  let B : Coordinates := ⟨T, .zero, T, .one⟩
  let RD : Coordinates := ⟨Two.mul T, .zero, .one, .neg .one⟩
  let RW : Coordinates := ⟨Four.mul T.sq, .neg .one, Two.mul T, (Two.mul T).neg⟩
  let RP : Coordinates := ⟨T.mul ((Three.mul T).add .one), T.neg, T.add .one, (Two.mul T).neg⟩
  let values := Values.cons t .nil
  ⟨sound (arc N X Z) (RD.scale (Two.mul T)) values rfl rfl rfl rfl,
    sound ((arc N X Y).mul (arc N Y Z)) (RW.scale (Two.mul N)) values rfl rfl rfl rfl,
    sound ((arc N X B).mul (arc N B Z)) (RP.scale (Two.mul N)) values rfl rfl rfl rfl⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The direct-endpoint and whole-word relative rotor is exactly the displayed
integer quaternion, with the corresponding two squared norm factors. -/
public theorem pell_direct_whole_relative (t : Int) :
    let two := Int.two
    let four := two.mul two
    let n := Int.one.add (two.mul (Int.square t))
    let f := Int.one.add (four.mul (Int.square t))
    let d : Quaternion := ⟨two.mul t, Int.zero, Int.one, Int.one.neg⟩
    let w : Quaternion := ⟨four.mul (Int.square t), Int.one.neg, two.mul t, (two.mul t).neg⟩
    let p : Quaternion := ⟨(four.mul t).mul n, two.mul t, Int.one.neg, Int.one.neg⟩
    And (Eq (d.mul w.conj) p)
      (Eq (p.dot p) ((two.mul n).mul (Int.square f))) :=
  let T := Expr.var Nat.zero
  let Two := Expr.one.double
  let Four := Two.mul Two
  let N := Expr.one.add (Two.mul T.sq)
  let F := Expr.one.add (Four.mul T.sq)
  let D : Coordinates := ⟨Two.mul T, .zero, .one, .neg .one⟩
  let W : Coordinates := ⟨Four.mul T.sq, .neg .one, Two.mul T, (Two.mul T).neg⟩
  let P : Coordinates := ⟨(Four.mul T).mul N, Two.mul T, .neg .one, .neg .one⟩
  let values := Values.cons t .nil
  And.intro (sound (D.mul W.conj) P values rfl rfl rfl rfl)
    ((P.dot P).sound ((Two.mul N).mul F.sq) values rfl)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The canonical Pell relative rotor and a fixed integral right-join relative
rotor have a noncommuting body part on the common coordinate carrier. -/
public theorem pell_right_join_commutator_difference (t : Int) :
    let two := Int.two
    let four := two.mul two
    let three := two.add Int.one
    let five := four.add Int.one
    let seven := four.add three
    let n := Int.one.add (two.mul (Int.square t))
    let a : Quaternion := ⟨(four.mul t).mul n, two.mul t, Int.one.neg, Int.one.neg⟩
    let b : Quaternion := ⟨three.mul five, Int.zero, four.neg, three⟩
    let r : Quaternion := ⟨Int.zero, (two.mul seven).neg, ((four.mul three).mul t).neg,
      ((four.mul four).mul t).neg⟩
    let m := (two.mul (five.mul five)).mul n
    And (Eq ((a.mul b).add (b.mul a).neg) r)
      (Eq (r.dot r) (four.mul (m.sub Int.one))) :=
  let T := Expr.var Nat.zero
  let Two := Expr.one.double
  let Four := Two.mul Two
  let Three := Two.add .one
  let Five := Four.add .one
  let Seven := Four.add Three
  let N := Expr.one.add (Two.mul T.sq)
  let A : Coordinates := ⟨(Four.mul T).mul N, Two.mul T, .neg .one, .neg .one⟩
  let B : Coordinates := ⟨Three.mul Five, .zero, Four.neg, Three⟩
  let R : Coordinates := ⟨.zero, (Two.mul Seven).neg, ((Four.mul Three).mul T).neg,
    ((Four.mul Four).mul T).neg⟩
  let AB := A.mul B
  let BA := B.mul A
  let diff : Coordinates := ⟨AB.w.add BA.w.neg, AB.x.add BA.x.neg, AB.y.add BA.y.neg, AB.z.add BA.z.neg⟩
  let M := (Two.mul (Five.mul Five)).mul N
  let values := Values.cons t .nil
  And.intro (sound diff R values rfl rfl rfl rfl)
    ((R.dot R).sound (Four.mul (M.sub .one)) values rfl)

end D5.S3.Quantum.AURICOmega.PellLiteralTransport
