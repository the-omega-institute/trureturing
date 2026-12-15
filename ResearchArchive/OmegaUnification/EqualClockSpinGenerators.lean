/- GID: D5/S3/Quantum/AURICOmega/EqualClockSpinGenerators
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/EqualClockSpinGenerators
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Three actual acute equal-clock normal triangles with independent coherent spin axes. -/

module
prelude
public import OmegaMath.Algebra.Quaternion
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude

noncomputable section

namespace D5.S3.Quantum.AURICOmega.EqualClockSpinGenerators

open Omega

public def two : Int := Int.two
public def three : Int := two.add Int.one
public def four : Int := two.mul two
public def five : Int := four.add Int.one
public def nine : Int := three.mul three
public def twentyFive : Int := five.mul five
public def one : Quaternion := Quaternion.one
public def i : Quaternion := ⟨Int.zero,Int.one,Int.zero,Int.zero⟩
public def j : Quaternion := ⟨Int.zero,Int.zero,Int.one,Int.zero⟩
public def k : Quaternion := ⟨Int.zero,Int.zero,Int.zero,Int.one⟩
public def baseNormal : Quaternion := Quaternion.scale five i
public def axisNormal (u : Quaternion) : Quaternion :=
  (Quaternion.scale four i).add (Quaternion.scale three u)
public def outerDot : Int := four.mul five
public def middleDot : Int := four.mul four

public def EqualClockTriangle (u v : Quaternion) : Prop :=
  let n := baseNormal
  let p := axisNormal u
  let q := axisNormal v
  And (Eq (n.dot n) twentyFive) (And (Eq (p.dot p) twentyFive)
  (And (Eq (q.dot q) twentyFive) (And (Eq (n.dot p) outerDot)
  (And (Eq (p.dot q) middleDot) (Eq (q.dot n) outerDot)))))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The three actual registered normal triangles have the same ordered acute dot data. -/
public theorem registered_normal_triangle_data :
    And (EqualClockTriangle one j) (And (EqualClockTriangle j k) (EqualClockTriangle k one)) :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

public def stepLeft (n p : Quaternion) : Quaternion :=
  (Quaternion.scalar twentyFive).add (p.mul n.conj)

public def triangleLeft (u v : Quaternion) : Quaternion :=
  let n := baseNormal
  let p := axisNormal u
  let q := axisNormal v
  (stepLeft q n).mul ((stepLeft p q).mul (stepLeft n p))

public def commonFactor : Int := (two.mul nine).mul (twentyFive.mul twentyFive)
public def spinNumerator (e : Quaternion) : Quaternion := (Quaternion.scalar nine).add e
public def basedSpin (u v : Quaternion) : Quaternion :=
  (i.conj.mul (triangleLeft u v)).mul i

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The exact closed-path left factor numerators in ambient coordinates. -/
public theorem triangle_left_products :
    And (Eq (triangleLeft one j) (Quaternion.scale commonFactor (spinNumerator j)))
    (And (Eq (triangleLeft j k) (Quaternion.scale commonFactor (spinNumerator i)))
      (Eq (triangleLeft k one) (Quaternion.scale commonFactor (spinNumerator k.neg)))) :=
  ⟨Quaternion.ext rfl rfl rfl rfl,Quaternion.ext rfl rfl rfl rfl,Quaternion.ext rfl rfl rfl rfl⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- In the fixed based tangent registration X=iY the three coherent axes
are −j, i and k with common scalar component nine. -/
public theorem triangle_based_spin_products :
    And (Eq (basedSpin one j) (Quaternion.scale commonFactor (spinNumerator j.neg)))
    (And (Eq (basedSpin j k) (Quaternion.scale commonFactor (spinNumerator i)))
      (Eq (basedSpin k one) (Quaternion.scale commonFactor (spinNumerator k)))) :=
  ⟨Quaternion.ext rfl rfl rfl rfl,Quaternion.ext rfl rfl rfl rfl,Quaternion.ext rfl rfl rfl rfl⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Each based primitive spin numerator has squared norm eighty-two. -/
public theorem spin_numerator_norms :
    let s := (nine.mul nine).add Int.one
    And (Eq ((spinNumerator i).dot (spinNumerator i)) s)
      (And (Eq ((spinNumerator j).dot (spinNumerator j)) s)
        (Eq ((spinNumerator k).dot (spinNumerator k)) s)) :=
  ⟨rfl,rfl,rfl⟩

end D5.S3.Quantum.AURICOmega.EqualClockSpinGenerators
