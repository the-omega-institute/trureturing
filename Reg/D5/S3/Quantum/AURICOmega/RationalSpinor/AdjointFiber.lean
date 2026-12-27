import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.RationalSpinor.AdjointFiber
import Reg.Support.SingleDependentReadout

/-! The observation is the image of the first axis under the adjoint rotation. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.AdjointFiber
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.Quantum.AURICOmega.RationalSpinor.AdjointFiber
open Omega (Quaternion RatVec3)
open Omega.Geometry.Cayley3D (Ad)

private abbrev zero : Omega.Int := Omega.Int.zero

private theorem nativeEq {α : Type} {a b : α} (h : Omega.Eq a b) : a = b :=
  Omega.Eq.rec rfl h

private def isZero (n : Omega.Int) : Bool :=
  Omega.Int.rec (fun n => Omega.Nat.rec true (fun _ _ => false) n) (fun _ => false) n

private theorem one_nonzero : Quaternion.one.Nonzero := fun h =>
  Bool.false_ne_true (congrArg isZero (nativeEq h.left))

namespace TwoAxes

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature
    (Unit) (fun _ => Quaternion) (fun _ => RatVec3)

def actual : Realization signature :=
  realize signature
    (fun _ p x => Ad x (RatVec3.ofInt ⟨Omega.Int.one, Omega.Int.zero, Omega.Int.zero⟩))
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => ⟨⟨zero, zero, zero⟩, Omega.Nat.zero⟩) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (a b : Quaternion) (_ : a.Nonzero) (_ : b.Nonzero),
    Omega.Iff
      (Omega.And
        (RatVec3.Equiv (R.readout () () a)
          (Ad b (RatVec3.ofInt ⟨Omega.Int.one, Omega.Int.zero, Omega.Int.zero⟩)))
        (RatVec3.Equiv (Ad a (RatVec3.ofInt ⟨Omega.Int.zero, Omega.Int.one, Omega.Int.zero⟩))
          (Ad b (RatVec3.ofInt ⟨Omega.Int.zero, Omega.Int.one, Omega.Int.zero⟩))))
      (Omega.Ternion.RayEquiv a b)

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.false_ne_true (congrArg (fun v : Omega.Vec3 => isZero v.x)
    (nativeEq ((h Quaternion.one Quaternion.one one_nonzero one_nonzero).mpr
      (Omega.Ternion.RayEquiv.refl one_nonzero)).left)).symm

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), Quaternion.one, ⟨zero, zero, zero, zero⟩, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg (fun v : RatVec3 => isZero v.num.x) h)

def family : Registration arena (type_of% @adjoint_two_axes_iff_ray_equiv) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@adjoint_two_axes_iff_ray_equiv, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@adjoint_two_axes_iff_ray_equiv) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.AdjointFiber.TwoAxes.adjoint_two_axes_iff_ray_equiv
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.AdjointFiber.TwoAxes.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p x => Ad x (RatVec3.ofInt ⟨Omega.Int.one, Omega.Int.zero, Omega.Int.zero⟩))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalSpinor.AdjointFiber
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TwoAxes

end Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.AdjointFiber
