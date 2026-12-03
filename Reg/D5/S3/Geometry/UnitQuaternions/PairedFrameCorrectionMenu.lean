import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.UnitQuaternions.PairedFrameCorrectionMenu
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.UnitQuaternions.PairedFrameCorrectionMenu
open _root_.D5.S3.Geometry.UnitQuaternions.PairedFrameCorrectionMenu
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit
open _root_.D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment (Gate sign)

abbrev sig := SingleDependentReadout.signature Unit (fun _ => Gate) (fun _ => Q)

def measured : Realization sig := realize sig (fun _ _ p => corrector p) (fun e => nomatch e)
def erased : Realization sig := realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private def plusAddress : Gate := ((true,true,true),(true,true,true))
private def minusAddress : Gate := ((true,false,false),(true,true,true))

private theorem depends : ObservationalDependence sig measured := by
  intro _
  refine ⟨(),plusAddress,minusAddress,?_⟩
  change corrector plusAddress ≠ corrector minusAddress
  intro h
  have im := congrArg (fun x : Q => x.imJ) h
  rw [(paired_frame_correction_menu plusAddress).1,(paired_frame_correction_menu minusAddress).1] at im
  norm_num [plusAddress,minusAddress,sign] at im

abbrev probeArena : Arena where
  signature := sig
  Law observer := ∀ g : Gate,
    observer.readout () () g = ⟨180/181,0,
      19/181*((sign g.1.1*sign g.1.2.1+sign g.1.2.2)/2),
      19/181*((sign g.1.1*sign g.1.2.2-sign g.1.2.1)/2)⟩ ∧
    (∀ q : Q, frameScore q g = squaredOverlap q (corrector g)) ∧ menuLaw corrector

private theorem erased_fails : ¬probeArena.Law erased := by
  intro law
  have h := congrArg (fun x : Q => x.re) (law plusAddress).1
  change (0:ℝ) = 180/181 at h
  norm_num at h

def registrationEvidence : Registration probeArena (type_of% (@paired_frame_correction_menu)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@paired_frame_correction_menu, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity probeArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@paired_frame_correction_menu) (Realization sig) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.PairedFrameCorrectionMenu.paired_frame_correction_menu.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.PairedFrameCorrectionMenu.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨probeArena⟩
  objectArena := .source ⟨probeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source probeArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ p => corrector p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the measured native frame observation.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.PairedFrameCorrectionMenu
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","fn","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.UnitQuaternions.PairedFrameCorrectionMenu
