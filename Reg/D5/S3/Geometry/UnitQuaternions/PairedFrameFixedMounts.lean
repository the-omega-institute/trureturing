import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.UnitQuaternions.PairedFrameFixedMounts
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.UnitQuaternions.PairedFrameFixedMounts
open _root_.D5.S3.Geometry.UnitQuaternions.PairedFrameFixedMounts
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit
open _root_.D5.S3.Geometry.UnitQuaternions.QuaternionQuarticFrame (coord)

abbrev sig := SingleDependentReadout.signature Unit (fun _ => Mounts) (fun _ => ℝ)

def measured : Realization sig := realize sig (fun _ _ p => mean p) (fun e => nomatch e)
def erased : Realization sig := realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private def identityMounts : Mounts := (1,1)
private def imMounts : Mounts := (⟨0,1,0,0⟩,⟨0,1,0,0⟩)

private theorem identity_mean : mean identityMounts = 32400/32761 := by
  rw [(paired_frame_fixed_mounts identityMounts).1]
  norm_num [identityMounts,coord,Fin.sum_univ_four,coefficient,coefficientNumerator]

private theorem depends : ObservationalDependence sig measured := by
  intro _
  refine ⟨(),identityMounts,imMounts,?_⟩
  change mean identityMounts ≠ mean imMounts
  rw [identity_mean]
  have hi : mean imMounts = 1/2 := (paired_frame_fixed_mounts imMounts).2.2.2
  rw [hi]
  norm_num

abbrev probeArena : Arena where
  signature := sig
  Law observer := ∀ p : Mounts, mountLaw p (observer.readout () () p)

private theorem erased_fails : ¬probeArena.Law erased := by
  intro law
  have h := (law identityMounts).1
  change (0:ℝ) = _ at h
  norm_num [identityMounts,coord,Fin.sum_univ_four,coefficient,coefficientNumerator] at h

def registrationEvidence : Registration probeArena (type_of% (@paired_frame_fixed_mounts)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@paired_frame_fixed_mounts, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity probeArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@paired_frame_fixed_mounts) (Realization sig) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.PairedFrameFixedMounts.paired_frame_fixed_mounts.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.PairedFrameFixedMounts.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨probeArena⟩
  objectArena := .source ⟨probeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source probeArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ p => mean p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the measured native frame observation.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.PairedFrameFixedMounts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.UnitQuaternions.PairedFrameFixedMounts
