/- GID: D5/S3/Quantum/AURICOmega/WaistSpinCenter
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/WaistSpinCenter
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact rational acute subdivisions and coherent signs of waist octant loops. -/

module
prelude
public import OmegaMath.Algebra.Quaternion
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude

noncomputable section

namespace D5.S3.Quantum.AURICOmega.WaistSpinCenter

open Omega

public def two : Int := Int.two
public def three : Int := two.add Int.one
public def four : Int := two.mul two
public def five : Int := four.add Int.one
public def i : Quaternion := ⟨Int.zero,Int.one,Int.zero,Int.zero⟩
public def j : Quaternion := ⟨Int.zero,Int.zero,Int.one,Int.zero⟩
public def k : Quaternion := ⟨Int.zero,Int.zero,Int.zero,Int.one⟩
public def withScalar (c : Int) (e : Quaternion) : Quaternion := (Quaternion.scalar c).add e
public def splitProduct (e : Quaternion) : Quaternion :=
  (withScalar two e).mul (withScalar three e)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The acute rational 3-4-5 subdivisions of each positive coordinate quarter arc. -/
public theorem acute_quarter_direction_data :
    let IJ := (Quaternion.scale four i).add (Quaternion.scale three j)
    let JK := (Quaternion.scale four j).add (Quaternion.scale three k)
    let KI := (Quaternion.scale four k).add (Quaternion.scale three i)
    let d := five.mul five
    And (Eq (IJ.dot IJ) d) (And (Eq (JK.dot JK) d) (And (Eq (KI.dot KI) d)
    (And (Eq (i.dot IJ) four) (And (Eq (IJ.dot j) three)
    (And (Eq (j.dot JK) four) (And (Eq (JK.dot k) three)
    (And (Eq (k.dot KI) four) (Eq (KI.dot i) three)))))))) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The two canonical rational spin numerators compose into the quarter rotor. -/
public theorem acute_quarter_spin_product :
    And (Eq (splitProduct i) (Quaternion.scale five (withScalar Int.one i)))
      (And (Eq (splitProduct j) (Quaternion.scale five (withScalar Int.one j)))
        (Eq (splitProduct k) (Quaternion.scale five (withScalar Int.one k)))) :=
  ⟨rfl,rfl,rfl⟩

public def octantLeft : Quaternion :=
  ((withScalar Int.one j).mul (withScalar Int.one i)).mul (withScalar Int.one k)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Actual normal rotations about k,i,j in chronological order give the
positive signed octant-triangle numerator. -/
public theorem octant_triangle_left :
    Eq octantLeft (Quaternion.scale two (withScalar Int.one i)) :=
  Quaternion.ext rfl rfl rfl rfl

public def quarterNumerator : Quaternion := withScalar Int.one i
public def halfLoopNumerator : Quaternion := quarterNumerator.mul quarterNumerator

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Four coherent octant transports and two forward plus two inverse
octant transports have opposite central signs under the same normalization. -/
public theorem octant_loop_center_signs :
    And (Eq (halfLoopNumerator.mul halfLoopNumerator) (Quaternion.scalar four.neg))
      (Eq (halfLoopNumerator.conj.mul halfLoopNumerator) (Quaternion.scalar four)) :=
  ⟨rfl,rfl⟩

public def halfCircleP : Quaternion := (Quaternion.scale three i).add (Quaternion.scale four j)
public def halfCircleQ : Quaternion := (Quaternion.scale three.neg i).add (Quaternion.scale four j)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- A palindromic rational half circle has common ordered angles
with cosines 3/5, 7/25, 3/5 and exact antipodal endpoints. -/
public theorem acute_half_circle_direction_data :
    let d := five.mul five
    let seven := four.add three
    And (Eq (halfCircleP.dot halfCircleP) d) (And (Eq (halfCircleQ.dot halfCircleQ) d)
    (And (Eq (i.dot halfCircleP) three) (And (Eq (halfCircleP.dot halfCircleQ) seven)
      (Eq (halfCircleQ.dot i.neg) three)))) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

public def halfCircleSpin (e : Quaternion) : Quaternion :=
  (withScalar two e).mul ((withScalar four (Quaternion.scale three e)).mul (withScalar two e))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The exact positive canonical factors of the three acute half-circle
arcs multiply to the half-turn numerator 25 e. -/
public theorem acute_half_circle_spin :
    let d := five.mul five
    And (Eq (halfCircleSpin i) (Quaternion.scale d i))
      (And (Eq (halfCircleSpin j) (Quaternion.scale d j))
        (Eq (halfCircleSpin k) (Quaternion.scale d k))) :=
  ⟨Quaternion.ext rfl rfl rfl rfl,Quaternion.ext rfl rfl rfl rfl,Quaternion.ext rfl rfl rfl rfl⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- A second half circle in the same or opposite orientation gives
opposite central lifts under identical positive normalization. -/
public theorem acute_six_edge_center_signs :
    let d := five.mul five
    let D := d.mul d
    let a := halfCircleSpin k
    And (Eq (a.mul a) (Quaternion.scalar D.neg))
        (Eq (a.conj.mul a) (Quaternion.scalar D)) :=
  ⟨Quaternion.ext rfl rfl rfl rfl,Quaternion.ext rfl rfl rfl rfl⟩

end D5.S3.Quantum.AURICOmega.WaistSpinCenter
