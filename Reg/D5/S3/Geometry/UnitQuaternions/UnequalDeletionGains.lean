import Reg.D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity
import D5.S3.Geometry.UnitQuaternions.UnequalDeletionGains

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.UnitQuaternions.UnequalDeletionGains
open _root_.D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity (measured)
open _root_.D5.S3.Geometry.UnitQuaternions.UnequalDeletionGains
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity (actual erased noiseSignature)
open _root_.Reg.Support LeanInformationAudit

abbrev weightedArena : Arena where
  signature := noiseSignature
  Law observer := ∀ e, weightedLaw e (observer.readout () e)

private theorem erased_fails : ¬weightedArena.Law erased := by
  intro H
  obtain ⟨e,x,y,ne⟩ := NoisyPuncturedParity.registrationEvidence.dependence ()
  have hx := (H e).1 x
  have hy := (H e).1 y
  change (0 : ℝ) = measured e x at hx
  change (0 : ℝ) = measured e y at hy
  exact ne (hx.symm.trans hy)

def registrationEvidence : Registration weightedArena (type_of% (@unequal_deletion_gains)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@unequal_deletion_gains, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity weightedArena.Law actual erased erased_fails
  dependence := NoisyPuncturedParity.registrationEvidence.dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@unequal_deletion_gains) (Realization noiseSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.UnequalDeletionGains.unequal_deletion_gains.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.UnequalDeletionGains.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨weightedArena⟩
  objectArena := .source ⟨weightedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source weightedArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize noiseSignature (fun _ e i => measured e i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The state selects which exposure is omitted in the observed deletion law.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.UnequalDeletionGains
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.UnitQuaternions.UnequalDeletionGains
