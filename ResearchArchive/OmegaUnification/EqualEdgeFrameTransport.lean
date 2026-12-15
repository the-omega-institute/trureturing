/- GID: D5/S3/Quantum/AURICOmega/EqualEdgeFrameTransport
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/EqualEdgeFrameTransport
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact equal-edge normal graph transport and the signed frame kernel identity. -/

module
prelude
public import OmegaMath.Algebra.Quaternion
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude

noncomputable section

namespace D5.S3.Quantum.AURICOmega.EqualEdgeFrameTransport

open Omega

public def two : Int := Int.two
public def three : Int := two.add Int.one
public def four : Int := two.mul two
public def five : Int := four.add Int.one
public def six : Int := two.mul three
public def eight : Int := two.mul four
public def nine : Int := three.mul three
public def fifteen : Int := three.mul five
public def twentyThree : Int := (two.mul (five.mul two)).add three
public def thirtyOne : Int := (three.mul (five.mul two)).add Int.one
public def normalNorm : Int := fifteen.mul fifteen
public def edgeDot : Int := eight.mul fifteen
public def i : Quaternion := ⟨Int.zero,Int.one,Int.zero,Int.zero⟩
public def j : Quaternion := ⟨Int.zero,Int.zero,Int.one,Int.zero⟩
public def k : Quaternion := ⟨Int.zero,Int.zero,Int.zero,Int.one⟩
public def N : Quaternion := Quaternion.scale fifteen i
public def X : Quaternion := Quaternion.scale fifteen j
public def P (a b : Int) : Quaternion := ⟨nine.mul a,eight,eight,four.mul b⟩
public def P0 : Quaternion := P Int.one Int.one
public def P1 : Quaternion := P Int.one Int.one.neg
public def P2 : Quaternion := P Int.one.neg Int.one
public def P3 : Quaternion := P Int.one.neg Int.one.neg

public def IntermediateData (p : Quaternion) : Prop :=
  And (Eq (p.dot p) normalNorm) (And (Eq (N.dot p) edgeDot) (Eq (X.dot p) edgeDot))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Both waist normals and the four exact intermediate normals share one shell
and every selected edge has dot 120 on the shell of norm-square 225. -/
public theorem equal_edge_normal_data :
    And (Eq (N.dot N) normalNorm) (And (Eq (X.dot X) normalNorm)
    (And (IntermediateData P0) (And (IntermediateData P1)
      (And (IntermediateData P2) (IntermediateData P3))))) :=
  ⟨rfl,rfl,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩

public def stepLeft (n p : Quaternion) : Quaternion :=
  (Quaternion.scalar normalNorm).add (p.mul n.conj)
public def squareLeft (p : Quaternion) : Quaternion :=
  (stepLeft p N).mul ((stepLeft X p).mul ((stepLeft P0 X).mul (stepLeft N P0)))
public def basedSquare (p : Quaternion) : Quaternion :=
  (i.conj.mul (squareLeft p)).mul i
public def spinScale : Int := twentyThree.mul twentyThree
public def rawCommonFactor : Int :=
  let k := (two.mul (three.mul nine)).mul (five.mul (five.mul five))
  k.mul k
public def c0 : Quaternion := Quaternion.scalar spinScale
public def c1 : Quaternion :=
  ⟨spinScale.sub (four.mul four), (four.mul thirtyOne).neg,Int.zero,six.mul six⟩
public def c2 : Quaternion :=
  ⟨spinScale.sub (nine.mul nine),Int.zero,(nine.mul thirtyOne).neg,(six.mul six).neg⟩
public def c3 : Quaternion :=
  ⟨(six.mul six).mul (three.mul four), (four.mul thirtyOne).neg,(nine.mul thirtyOne).neg,Int.zero⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Exact coherent signed left numerator products of the four actual equal-edge square routes. -/
public theorem based_square_products :
    And (Eq (basedSquare P0) (Quaternion.scale rawCommonFactor c0))
      (And (Eq (basedSquare P1) (Quaternion.scale rawCommonFactor c1))
      (And (Eq (basedSquare P2) (Quaternion.scale rawCommonFactor c2))
        (Eq (basedSquare P3) (Quaternion.scale rawCommonFactor c3)))) :=
  ⟨Quaternion.ext rfl rfl rfl rfl,Quaternion.ext rfl rfl rfl rfl,
    Quaternion.ext rfl rfl rfl rfl,Quaternion.ext rfl rfl rfl rfl⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The four signed numerator factors have the same positive norm tag 529. -/
public theorem relative_spin_norms :
    let d := spinScale.mul spinScale
    And (Eq (c0.dot c0) d) (And (Eq (c1.dot c1) d)
      (And (Eq (c2.dot c2) d) (Eq (c3.dot c3) d))) :=
  ⟨rfl,rfl,rfl,rfl⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The exact parity-signed sum vanishes in the second waist gauge. -/
public theorem relative_spin_parallelogram : Eq (c0.add c3) (c1.add c2) :=
  Quaternion.ext rfl rfl rfl rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The signed linear observation with coefficients −j,j,j,−j has zero
numerator in both conditional waist averages. -/
public theorem signed_mode_kernel :
    And (Eq (((j.neg.add j).add j).add j.neg) Quaternion.zero)
      (Eq ((((j.neg.mul c0).add (j.mul c1)).add (j.mul c2)).add (j.neg.mul c3)) Quaternion.zero) :=
  ⟨Quaternion.ext rfl rfl rfl rfl,Quaternion.ext rfl rfl rfl rfl⟩

end D5.S3.Quantum.AURICOmega.EqualEdgeFrameTransport
