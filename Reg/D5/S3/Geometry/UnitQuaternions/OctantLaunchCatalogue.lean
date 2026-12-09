import D5.S3.Geometry.UnitQuaternions.OctantLaunchCatalogue
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Geometry.UnitQuaternions.OctantLaunchCatalogue

open _root_.D5.S3.Geometry.UnitQuaternions.OctantLaunchCatalogue
open _root_.D5.S3.Geometry.UnitQuaternions.OctantLaunchLabelCollision (eligibleSchedules)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev signature : Signature :=
  SingleDependentReadout.signature Unit (fun _ => Bool) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ paired =>
    if paired then canonicalSchedules.card else eligibleSchedules.toFinset.card) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := r.readout () () false = 60 ∧ r.readout () () true = 30

private theorem rejects_erasure : ¬ arena.Law erased := by
  intro valid
  exact Nat.zero_ne_add_one 59 valid.1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem depends : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), false, true, ?_⟩
  change eligibleSchedules.toFinset.card ≠ canonicalSchedules.card
  rw [native_counts.1, native_counts.2]
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def source : Registration arena (type_of% (@native_counts)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨native_counts, erased, rejects_erasure⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased rejects_erasure
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@native_counts) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.OctantLaunchCatalogue.native_counts.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.OctantLaunchCatalogue.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ paired =>
    if paired then canonicalSchedules.card else eligibleSchedules.toFinset.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.UnitQuaternions.OctantLaunchCatalogue
