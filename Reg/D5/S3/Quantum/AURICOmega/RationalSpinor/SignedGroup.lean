import D5.S3.Quantum.AURICOmega.RationalSpinor.SignedGroup
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the first quaternion in the group and heap laws of signed rational unit
quaternions. The rejected realization replaces it by one in the value of `[x, z, z]`. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.SignedGroup

open _root_.D5.S3.Quantum.AURICOmega.RationalSpinor.SignedGroup
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (PythSpinor)

noncomputable section

namespace SignedGroupAndHeapLaws

private abbrev sig : Signature := signature Unit (fun _ => PythSpinor) (fun _ => PythSpinor)

private def actual : Realization sig :=
  realize sig (fun _ _ s => s) (fun e => nomatch e)

/-- The first quaternion is replaced by one as the value of `[x, z, z]`. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => PythSpinor.groupOps.one) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ x y z u v : PythSpinor,
      Omega.And PythSpinor.groupOps.Laws
        (Omega.And (((x.mul x.conj).mul z).Equivalent z)
          (Omega.And (((x.mul z.conj).mul z).Equivalent (R.readout () () x))
            (((((x.mul y.conj).mul z).mul u.conj).mul v).Equivalent
              ((x.mul y.conj).mul ((z.mul u.conj).mul v)))))

/-- The quaternion minus one. -/
private def minusOne : PythSpinor := ⟨⟨-1, 0, 0, 0⟩, 0, .same⟩

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  absurd (show (-1 : Int) = 1 from
    congrArg Omega.Quaternion.w (h minusOne PythSpinor.groupOps.one PythSpinor.groupOps.one
      PythSpinor.groupOps.one PythSpinor.groupOps.one).2.2.1) (by decide)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨(), minusOne, PythSpinor.groupOps.one, fun h =>
    absurd (show (-1 : Int) = 1 from congrArg (fun p => p.num.w) h) (by decide)⟩

def source : Registration arena (type_of% @signed_group_and_heap_laws) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@signed_group_and_heap_laws, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@signed_group_and_heap_laws) (Realization sig) Unit Unit where
  unitName := .str ``signed_group_and_heap_laws "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalSpinor.SignedGroup
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SignedGroupAndHeapLaws

end

end Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.SignedGroup
