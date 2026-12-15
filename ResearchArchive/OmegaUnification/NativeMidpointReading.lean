/- GID: D5/S3/Quantum/AURICOmega/NativeMidpointReading
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/NativeMidpointReading
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Signed native midpoint and address-55 quaternion readings. -/

module
prelude
public import D5.S3.Quantum.AURICOmega.TaggedBilateralDivisibility
import all OmegaMath.Algebra.Quaternion
import all OmegaInit.Prelude

noncomputable section

namespace D5.S3.Quantum.AURICOmega.NativeMidpointReading

open Omega Omega.Quaternion.Polynomial
open D5.S3.Quantum.AURICOmega.TaggedBilateralDivisibility

private def withQuaternion (q : Quaternion) (rest : Values) : Values :=
  .cons q.w (.cons q.x (.cons q.y (.cons q.z rest)))

private def axisI : Quaternion := ⟨Int.zero, Int.one, Int.zero, Int.zero⟩
private def axisICoordinates : Coordinates := ⟨.zero, .one, .zero, .zero⟩

private def addressLeft : Quaternion := ⟨Int.one, Int.one.neg, Int.one.neg, Int.one⟩
private def addressRight : Quaternion := ⟨Int.one, Int.one.neg, Int.one, Int.one.neg⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The integer numerator of address 55 gives the stated oriented Hopf coordinate. -/
public theorem address_fifty_five_hopf_coordinate (q : Quaternion) :
    let image := bilateral addressLeft addressRight q
    let scale := Int.two.mul (Int.two.mul (Int.two.mul (Int.two.mul Int.two)))
    Eq (((image.mul axisI).mul image.conj).z)
      (scale.mul ((q.w.mul q.x).sub (q.y.mul q.z))) :=
  let coordinates := Coordinates.variables Nat.zero
  let one : Expr := .one
  let left : Coordinates := ⟨one, one.neg, one.neg, one⟩
  let right : Coordinates := ⟨one, one.neg, one, one.neg⟩
  let image := (left.mul coordinates).mul right.conj
  let scale := one.double.double.double.double.double
  let target := scale.mul ((coordinates.w.mul coordinates.x).sub (coordinates.y.mul coordinates.z))
  (((image.mul axisICoordinates).mul image.conj).z).sound target (withQuaternion q .nil) rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Reading the first imaginary axis after the inverse midpoint factor. -/
public theorem inverse_midpoint_hopf_coordinates (q : Quaternion) :
    let u : Quaternion := ⟨Int.one, q.x, q.y, q.z⟩
    Eq ((u.conj.mul axisI).mul u)
      ⟨Int.zero, ((Int.one.add (q.x.mul q.x)).sub (q.y.mul q.y)).sub (q.z.mul q.z),
        Int.two.mul ((q.x.mul q.y).sub q.z), Int.two.mul ((q.x.mul q.z).add q.y)⟩ :=
  let variables := Coordinates.variables Nat.zero
  let u : Coordinates := ⟨.one, variables.x, variables.y, variables.z⟩
  let lhs := (u.conj.mul axisICoordinates).mul u
  let values := withQuaternion q .nil
  let one : Expr := .one
  let two := one.double
  Quaternion.ext
    (lhs.w.sound .zero values rfl)
    (lhs.x.sound (((one.add (u.x.mul u.x)).sub (u.y.mul u.y)).sub (u.z.mul u.z)) values rfl)
    (lhs.y.sound (two.mul ((u.x.mul u.y).sub u.z)) values rfl)
    (lhs.z.sound (two.mul ((u.x.mul u.z).add u.y)) values rfl)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Changing the input along the first imaginary axis exposes the midpoint order. -/
public theorem midpoint_order_coordinate (u : Quaternion) (r s : Int) :
    let probe : Quaternion := ⟨r, s, Int.zero, Int.zero⟩
    Eq (((u.mul probe).y).sub (probe.mul u).y) ((Int.two.mul u.z).mul s) :=
  let U := Coordinates.variables Nat.zero
  let variables := Coordinates.variables Nat.zero.succ.succ.succ.succ
  let probe : Coordinates := ⟨variables.w, variables.x, .zero, .zero⟩
  let component := (U.mul probe).y.sub (probe.mul U).y
  let target := (Expr.one.double.mul U.z).mul probe.x
  component.sound target (withQuaternion u (.cons r (.cons s .nil))) rfl
