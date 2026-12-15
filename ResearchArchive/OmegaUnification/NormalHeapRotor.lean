/- GID: D5/S3/Quantum/AURICOmega/NormalHeapRotor
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/NormalHeapRotor
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact square relation between the homogeneous normal rotor and the existing Omega heap difference. -/

module
prelude
public import D5.S3.Quantum.AURICOmega.BodyNormalRotor
public import OmegaMath.Ternion.Heap.Core
import all D5.S3.Quantum.AURICOmega.BodyNormalRotor
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude

noncomputable section

namespace D5.S3.Quantum.AURICOmega.NormalHeapRotor

open Omega Omega.Quaternion.Polynomial
open D5.S3.Quantum.AURICOmega.BodyNormalRotor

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

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem quaternion_mul_one (q : Quaternion) : Eq (q.mul Quaternion.one) q :=
  let X := Coordinates.variables Nat.zero
  sound (X.mul (Coordinates.scalar Expr.one)) X (inputs q .nil) rfl rfl rfl rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The homogeneous squared left normal rotor differs from the ordered
heap difference by an explicit scalar norm defect. -/
public theorem left_rotor_square_defect (n p : Quaternion) :
    let d := n.dot n
    let a := n.dot p
    Eq ((leftRotor n p).mul (leftRotor n p))
      ((Quaternion.scale (Int.two.mul (d.add a)) (p.mul n.conj)).add
        (Quaternion.scalar (d.mul (d.sub (p.dot p))))) :=
  let N := Coordinates.variables Nat.zero
  let P := Coordinates.variables four
  let v := inputs n (inputs p .nil)
  let d := N.dot N
  let a := N.dot P
  let E := P.mul N.conj
  let L := cadd (Coordinates.scalar d) E
  let rhs := cadd (E.scale (Expr.one.double.mul (d.add a)))
    (Coordinates.scalar (d.mul (d.sub (P.dot P))))
  sound (L.mul L) rhs v rfl rfl rfl rfl

/-- Equal registered normal norms identify the square of the canonical
rotor numerator with a positive scalar multiple of the original heap. -/
public theorem left_rotor_square_heap (n p : Quaternion) (h : Eq (n.dot n) (p.dot p)) :
    let d := n.dot n
    let a := n.dot p
    Eq ((leftRotor n p).mul (leftRotor n p))
      (Quaternion.scale (Int.two.mul (d.add a)) (Ternion.triad p n Quaternion.one)) :=
  let d := n.dot n
  let a := n.dot p
  let Q := Quaternion.scale (Int.two.mul (d.add a)) (p.mul n.conj)
  have zeroDefect : Eq (d.mul (d.sub (p.dot p))) Int.zero :=
    (congrArg d.mul (Int.sub_eq_zero.mpr h)).trans (Int.mul_zero d)
  (left_rotor_square_defect n p).trans
    ((congrArg (fun z => Q.add (Quaternion.scalar z)) zeroDefect).trans
      ((Quaternion.ext (Int.add_zero Q.w) (Int.add_zero Q.x) (Int.add_zero Q.y) (Int.add_zero Q.z)).trans
        (congrArg (Quaternion.scale (Int.two.mul (d.add a))) (quaternion_mul_one (p.mul n.conj)).symm)))

end D5.S3.Quantum.AURICOmega.NormalHeapRotor
