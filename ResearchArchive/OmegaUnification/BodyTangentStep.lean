/- GID: D5/S3/Quantum/AURICOmega/BodyTangentStep
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/BodyTangentStep
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact integer numerator and divisor guard for registered tangent reflection transport. -/

module
prelude
public import OmegaMath.Algebra.Quaternion
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude

noncomputable section

namespace D5.S3.Quantum.AURICOmega.BodyTangentStep

open Omega Omega.Quaternion.Polynomial

private def four : Nat := Nat.zero.succ.succ.succ.succ

private def inputs (q : Quaternion) (rest : Values) : Values :=
  .cons q.w (.cons q.x (.cons q.y (.cons q.z rest)))

private def cadd (a b : Coordinates) : Coordinates :=
  ⟨a.w.add b.w,a.x.add b.x,a.y.add b.y,a.z.add b.z⟩

private def cneg (a : Coordinates) : Coordinates :=
  ⟨a.w.neg,a.x.neg,a.y.neg,a.z.neg⟩

private def eval (a : Coordinates) (v : Values) : Quaternion :=
  ⟨a.w.eval v,a.x.eval v,a.y.eval v,a.z.eval v⟩

private theorem sound (a b : Coordinates) (v : Values)
    (hw : Eq a.w.normalize b.w.normalize) (hx : Eq a.x.normalize b.x.normalize)
    (hy : Eq a.y.normalize b.y.normalize) (hz : Eq a.z.normalize b.z.normalize) :
    Eq (eval a v) (eval b v) :=
  Quaternion.ext (a.w.sound b.w v hw) (a.x.sound b.x v hx)
    (a.y.sound b.y v hy) (a.z.sound b.z v hz)

public def tangentStep (n p q : Quaternion) : Quaternion :=
  let w := n.add p
  (Quaternion.scale (w.dot w) q).sub (Quaternion.scale (Int.two.mul (p.dot q)) w)

private def tangentExpr (n p q : Coordinates) : Coordinates :=
  let w := cadd n p
  cadd (q.scale (w.dot w)) (cneg (w.scale (Expr.one.double.mul (p.dot q))))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The exact target normal dot of the one-Householder tangent numerator. -/
public theorem tangent_step_target_dot (n p q : Quaternion) :
    Eq (p.dot (tangentStep n p q)) ((p.dot q).mul ((n.dot n).sub (p.dot p))) :=
  let N := Coordinates.variables Nat.zero
  let P := Coordinates.variables four
  let Q := Coordinates.variables (four.add four)
  let v := inputs n (inputs p (inputs q .nil))
  (P.dot (tangentExpr N P Q)).sound
    ((P.dot Q).mul ((N.dot N).sub (P.dot P))) v rfl

/-- Equal normal lengths give exact target tangency. -/
public theorem tangent_step_registered (n p q : Quaternion)
    (h : Eq (n.dot n) (p.dot p)) :
    Eq (p.dot (tangentStep n p q)) Int.zero :=
  (tangent_step_target_dot n p q).trans
    ((congrArg (p.dot q).mul (Int.sub_eq_zero.mpr h)).trans (Int.mul_zero (p.dot q)))

set_option maxRecDepth 4096 in
set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The raw tandem reflection dot defect depends only on the original
normal dot products. -/
public theorem tangent_step_dot_defect (n p q r : Quaternion) :
    let w := n.add p
    let d := w.dot w
    Eq (((tangentStep n p q).dot (tangentStep n p r)).sub
      ((d.mul d).mul (q.dot r)))
      ((Int.two.mul d).neg.mul
        (((p.dot r).mul (n.dot q)).add ((p.dot q).mul (n.dot r)))) :=
  let N := Coordinates.variables Nat.zero
  let P := Coordinates.variables four
  let Q := Coordinates.variables (four.add four)
  let R := Coordinates.variables ((four.add four).add four)
  let v := inputs n (inputs p (inputs q (inputs r .nil)))
  let W := cadd N P
  let D := W.dot W
  (((tangentExpr N P Q).dot (tangentExpr N P R)).sub
    ((D.mul D).mul (Q.dot R))).sound
    ((Expr.one.double.mul D).neg.mul (((P.dot R).mul (N.dot Q)).add ((P.dot Q).mul (N.dot R)))) v rfl

set_option maxRecDepth 4096 in
set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The exact reversal defect, before imposing the tangent and equal-normal conditions. -/
public theorem tangent_step_reverse_defect (n p q : Quaternion) :
    let w := n.add p
    let d := w.dot w
    Eq (tangentStep p n (tangentStep n p q))
      ((Quaternion.scale (d.mul d) q).add
        (Quaternion.scale (Int.two.mul
          ((((n.dot n).sub (p.dot p)).mul (p.dot q)).sub (d.mul (n.dot q)))) w)) :=
  let N := Coordinates.variables Nat.zero
  let P := Coordinates.variables four
  let Q := Coordinates.variables (four.add four)
  let v := inputs n (inputs p (inputs q .nil))
  let W := cadd N P
  let D := W.dot W
  let rhs := cadd (Q.scale (D.mul D))
    (W.scale (Expr.one.double.mul ((((N.dot N).sub (P.dot P)).mul (P.dot Q)).sub (D.mul (N.dot Q)))))
  sound (tangentExpr P N (tangentExpr N P Q)) rhs v rfl rfl rfl rfl

set_option maxRecDepth 4096 in
set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The bilateral rotor numerator splits into the single tangent reflection
plus an exact original-normal defect. -/
public theorem bilateral_tangent_raw_formula (n p q : Quaternion) :
    let s := n.dot n
    let t := p.dot p
    let c := n.dot p
    let A := (Quaternion.scalar s).add (p.mul n.conj)
    let B := (Quaternion.scalar s).add (n.conj.mul p)
    Eq ((A.mul q).mul B)
      ((Quaternion.scale s (tangentStep n p q)).add
        (Quaternion.scale (Int.two.mul (n.dot q))
          ((Quaternion.scale (s.add (Int.two.mul c)) p).sub (Quaternion.scale t n)))) :=
  let N := Coordinates.variables Nat.zero
  let P := Coordinates.variables four
  let Q := Coordinates.variables (four.add four)
  let v := inputs n (inputs p (inputs q .nil))
  let s := N.dot N
  let t := P.dot P
  let c := N.dot P
  let A := cadd (Coordinates.scalar s) (P.mul N.conj)
  let B := cadd (Coordinates.scalar s) (N.conj.mul P)
  let two := Expr.one.double
  let rhs := cadd ((tangentExpr N P Q).scale s)
    ((cadd (P.scale (s.add (two.mul c))) (cneg (N.scale t))).scale
      (two.mul (N.dot Q)))
  sound ((A.mul Q).mul B) rhs v rfl rfl rfl rfl

/-- The correction divided by d is integer exactly when its coordinatewise
multiple can be divided, given an explicit Bezout vector for w. -/
public theorem primitive_scalar_guard (d k : Int) (w v : Quaternion)
    (h : Eq (w.dot v) Int.one) :
    Iff (Exists (fun q : Quaternion => Eq (Quaternion.scale d q) (Quaternion.scale k w)))
      (Exists (fun z : Int => Eq (d.mul z) k)) :=
  Iff.intro
    (fun hq => hq.elim (fun q eq =>
      Exists.intro (q.dot v)
        ((Quaternion.dot_scale d q v).symm.trans
          ((congrArg (fun x : Quaternion => x.dot v) eq).trans
            ((Quaternion.dot_scale k w v).trans
              ((congrArg k.mul h).trans (Int.mul_one k)))))))
    (fun hz => hz.elim (fun z eq =>
      Exists.intro (Quaternion.scale z w)
        ((Quaternion.scale_mul w d z).trans (congrArg (fun t : Int => Quaternion.scale t w) eq))))

end D5.S3.Quantum.AURICOmega.BodyTangentStep
