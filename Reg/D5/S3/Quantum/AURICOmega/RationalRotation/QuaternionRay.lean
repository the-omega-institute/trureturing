import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.RationalRotation.QuaternionRay
import Reg.Support.UniverseSingleReadout

/-! Observations of rotation matrices of integer quaternions. Every rejected family has the zero
matrix as its value. The statements about the trace and about unit representatives contain core sums
or products of numbers and have no registration here. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace Reg.D5.S3.Quantum.AURICOmega.RationalRotation.QuaternionRay
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.Quantum.AURICOmega.RationalRotation.QuaternionRay
open Omega (Quaternion Vec3 RatVec3 RatMat3)
open Omega.Geometry.Cayley3D

private theorem nativeEq {α : Type} {a b : α} (h : Omega.Eq a b) : a = b :=
  Omega.Eq.rec rfl h

private def isZero (n : Omega.Int) : Bool :=
  Omega.Int.rec (fun n => Omega.Nat.rec true (fun _ _ => false) n) (fun _ => false) n

private abbrev zeroRow : Vec3 := ⟨Omega.Int.zero, Omega.Int.zero, Omega.Int.zero⟩

private abbrev zeroMatrix : RatMat3 := ⟨⟨zeroRow, zeroRow, zeroRow⟩, Omega.Nat.zero⟩

private def firstEntryZero (m : RatMat3) : Bool := isZero m.num.row1.x

private abbrev origin : Quaternion :=
  ⟨Omega.Int.zero, Omega.Int.zero, Omega.Int.zero, Omega.Int.zero⟩

private abbrev firstAxis : Vec3 := ⟨Omega.Int.one, Omega.Int.zero, Omega.Int.zero⟩

namespace Conjugate

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Unit)
    (fun _ => Quaternion) (fun _ => RatMat3)

def actual : Realization signature :=
  realize signature (fun _ _ x => adjointMatrix x.conj)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => zeroMatrix) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ p : Quaternion,
    Omega.And (∀ v : RatVec3, Omega.Eq ((adjointMatrix p).apply v) (Ad p v))
      (Omega.Eq (R.readout () () p) (adjointMatrix p).transpose)

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.false_ne_true (congrArg firstEntryZero (nativeEq (h Quaternion.one).right)).symm

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), Quaternion.one, origin, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg firstEntryZero h)

def family : Registration arena (type_of% @adjoint_matrix_conj) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@adjoint_matrix_conj, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@adjoint_matrix_conj) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.RationalRotation.QuaternionRay.Conjugate.adjoint_matrix_conj
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RationalRotation.QuaternionRay.Conjugate.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => adjointMatrix x.conj)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalRotation.QuaternionRay
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Conjugate

namespace HalfTurn

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Unit)
    (fun _ => Vec3) (fun _ => RatMat3)

def actual : Realization signature :=
  realize signature (fun _ _ x => halfTurn x)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => zeroMatrix) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ v : Vec3,
    Omega.And
      (∀ t : Omega.Int, Omega.Not (Omega.Eq t Omega.Int.zero) →
        RatMat3.Equiv (Cayley (RatVec3.divide v t)) (adjointMatrix ⟨t, v.x, v.y, v.z⟩))
      (Omega.Eq (R.readout () () v) (adjointMatrix ⟨Omega.Int.zero, v.x, v.y, v.z⟩))

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.false_ne_true (congrArg firstEntryZero (nativeEq (h firstAxis).right)).symm

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), firstAxis, zeroRow, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg firstEntryZero h)

def family : Registration arena (type_of% @adjoint_matrix_scalar_cases) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@adjoint_matrix_scalar_cases, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@adjoint_matrix_scalar_cases) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.RationalRotation.QuaternionRay.HalfTurn.adjoint_matrix_scalar_cases
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RationalRotation.QuaternionRay.HalfTurn.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => halfTurn x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalRotation.QuaternionRay
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HalfTurn

namespace UniqueRay

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Unit)
    (fun _ => Quaternion) (fun _ => RatMat3)

def actual : Realization signature :=
  realize signature (fun _ _ x => adjointMatrix x)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => zeroMatrix) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ r : RatMat3,
    Omega.Iff r.SpecialOrthogonal
      (Omega.Exists (fun p : Quaternion =>
        Omega.And p.Nonzero
          (Omega.And (RatMat3.Equiv (R.readout () () p) r)
            (∀ q : Quaternion, q.Nonzero →
              Omega.Iff (RatMat3.Equiv (adjointMatrix q) r) (Omega.Ternion.RayEquiv q p)))))

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Omega.Exists.elim ((h RatMat3.one).mp ⟨Omega.rfl, Omega.rfl⟩) fun _ e =>
    Bool.false_ne_true (congrArg (fun m : Omega.Mat3 => isZero m.row1.x)
      (nativeEq e.right.left)).symm

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), Quaternion.one, origin, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg firstEntryZero h)

def family : Registration arena (type_of% @special_orthogonal_iff_unique_ray) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@special_orthogonal_iff_unique_ray, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@special_orthogonal_iff_unique_ray) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.RationalRotation.QuaternionRay.UniqueRay.special_orthogonal_iff_unique_ray
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RationalRotation.QuaternionRay.UniqueRay.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => adjointMatrix x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalRotation.QuaternionRay
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end UniqueRay

end Reg.D5.S3.Quantum.AURICOmega.RationalRotation.QuaternionRay
