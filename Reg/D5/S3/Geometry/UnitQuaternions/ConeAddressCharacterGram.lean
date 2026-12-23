import D5.S3.Geometry.UnitQuaternions.ConeAddressCharacterGram
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressCharacterGram

open _root_.D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants (Corner)
open _root_.D5.S3.Geometry.UnitQuaternions.ConeAddressCharacterGram
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev Labels := Corner × Corner × Side × Side

private abbrev signature : Signature :=
  SingleDependentReadout.signature Unit (fun _ => Labels) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature (fun _ _ ⟨s,t,i,j⟩ => phaseFixedPairing s t i j) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (s t : Corner) (i j : Side),
    r.readout () () (s,t,i,j) = (if s=t then twelveCopyBlock t i j else 0)/729

private theorem rejects_erasure : ¬ arena.Law erased := by
  intro law
  have wrong := law 0 0 0 0
  change (0 : ℚ) = _ at wrong
  norm_num [twelveCopyBlock,characterBlock] at wrong

private theorem depends : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(),(0,0,0,0),(0,(1,0),0,0),?_⟩
  change phaseFixedPairing 0 0 0 0 ≠ phaseFixedPairing 0 (1,0) 0 0
  rw [phase_fixed_character_pairing, phase_fixed_character_pairing]
  norm_num [twelveCopyBlock,characterBlock,show (0 : Corner) ≠ (1,0) from by decide]

def source : Registration arena (type_of% (@phase_fixed_character_pairing)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨phase_fixed_character_pairing, erased, rejects_erasure⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased rejects_erasure
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@phase_fixed_character_pairing) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.ConeAddressCharacterGram.phase_fixed_character_pairing.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressCharacterGram.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ ⟨s,t,i,j⟩ => phaseFixedPairing s t i j) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressCharacterGram
