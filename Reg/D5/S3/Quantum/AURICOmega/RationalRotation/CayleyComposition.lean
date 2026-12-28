import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.RationalRotation.CayleyComposition
import Reg.Support.UniverseSingleReadout

/-! Observations of the composed parameter's matrix and of the half-turn. Every rejected family has
the zero matrix as its value. The inversion law contains a core integer sum and has no registration
here. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace Reg.D5.S3.Quantum.AURICOmega.RationalRotation.CayleyComposition
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.Quantum.AURICOmega.RationalRotation.CayleyComposition
open Omega (Vec3 RatVec3 RatMat3 IntRatio)
open Omega.Geometry.Cayley3D

private theorem nativeEq {α : Type} {a b : α} (h : Omega.Eq a b) : a = b :=
  Omega.Eq.rec rfl h

private def isZero (n : Omega.Int) : Bool :=
  Omega.Int.rec (fun n => Omega.Nat.rec true (fun _ _ => false) n) (fun _ => false) n

private abbrev zeroRow : Vec3 := ⟨Omega.Int.zero, Omega.Int.zero, Omega.Int.zero⟩

private abbrev zeroMatrix : RatMat3 := ⟨⟨zeroRow, zeroRow, zeroRow⟩, Omega.Nat.zero⟩

private def firstEntryZero (m : RatMat3) : Bool := isZero m.num.row1.x

private abbrev origin : RatVec3 := ⟨zeroRow, Omega.Nat.zero⟩

private abbrev firstAxis : RatVec3 :=
  ⟨⟨Omega.Int.one, Omega.Int.zero, Omega.Int.zero⟩, Omega.Nat.zero⟩

private abbrev secondAxis : RatVec3 :=
  ⟨⟨Omega.Int.zero, Omega.Int.one, Omega.Int.zero⟩, Omega.Nat.zero⟩

namespace Composition

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (RatVec3)
    (fun _ => RatVec3) (fun _ => RatMat3)

def actual : Realization signature :=
  realize signature (fun _ p x => Cayley (gibbsCompose p x))
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => zeroMatrix) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ a b : RatVec3,
    Omega.And
      (Omega.Not (IntRatio.Equivalent (a.dot3 b) (IntRatio.ofInt Omega.Int.one)) →
        RatMat3.Equiv ((Cayley a).mul (Cayley b)) (R.readout () a b))
      (Omega.Iff
        (Omega.Exists (fun c : RatVec3 => RatMat3.Equiv (Cayley c) ((Cayley a).mul (Cayley b))))
        (Omega.Not (IntRatio.Equivalent (a.dot3 b) (IntRatio.ofInt Omega.Int.one))))

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.false_ne_true (congrArg (fun m : Omega.Mat3 => isZero m.row1.x)
    (nativeEq ((h origin origin).left
      (fun e => Bool.false_ne_true (congrArg isZero (nativeEq e)).symm))))

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨origin, origin, secondAxis, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg firstEntryZero h)

def family : Registration arena (type_of% @rodrigues_composition) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rodrigues_composition, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rodrigues_composition) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.RationalRotation.CayleyComposition.Composition.rodrigues_composition
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RationalRotation.CayleyComposition.Composition.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => Cayley (gibbsCompose p x))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalRotation.CayleyComposition
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Composition

namespace HalfTurn

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Unit)
    (fun _ => RatVec3) (fun _ => RatMat3)

def actual : Realization signature :=
  realize signature (fun _ _ x => halfTurn x.num)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => zeroMatrix) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n : RatVec3) (_ : n.num.pure.Nonzero),
    RatMat3.Equiv ((Cayley n).mul (Cayley (sphereInverse n))) (R.readout () () n)

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.false_ne_true (congrArg (fun m : Omega.Mat3 => isZero m.row1.x)
    (nativeEq (h firstAxis
      (fun e => Bool.false_ne_true (congrArg isZero (nativeEq e.right.left))))))

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), firstAxis, origin, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg firstEntryZero h)

def family : Registration arena (type_of% @half_turn_factorization) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@half_turn_factorization, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@half_turn_factorization) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.RationalRotation.CayleyComposition.HalfTurn.half_turn_factorization
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RationalRotation.CayleyComposition.HalfTurn.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => halfTurn x.num)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalRotation.CayleyComposition
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HalfTurn

end Reg.D5.S3.Quantum.AURICOmega.RationalRotation.CayleyComposition
