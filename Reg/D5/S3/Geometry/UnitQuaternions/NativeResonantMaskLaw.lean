import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.UnitQuaternions.NativeResonantMaskLaw
import Reg.D5.S3.Geometry.UnitQuaternions.WrongTurnParitySeparation
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.UnitQuaternions.NativeResonantMaskLaw
open _root_.D5.S3.Geometry.UnitQuaternions.WrongTurnParitySeparation
open _root_.D5.S3.Geometry.UnitQuaternions.NativeResonantMaskLaw
open _root_.Reg.D5.S3.Geometry.UnitQuaternions.WrongTurnParitySeparation (comparisonSignature measured erased)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit
open MeasureTheory
open _root_.D5.S3.Geometry.UnitQuaternions.PrimeFlipMountIdentification.PrimeMixture (M1)

private def twoLaws : Comparison := ⟨⟨1,1,1⟩, Measure.dirac 1, Measure.dirac 0⟩

private theorem point_admissible (x : ℝ) : admissible (Measure.dirac x) :=
  ⟨integrable_dirac (by simp), integrable_dirac (by simp)⟩

abbrev resonanceArena : Arena where
  signature := comparisonSignature
  Law observer := ∀ e, resonantLaw e (observer.readout () e)

private theorem erased_fails : ¬resonanceArena.Law erased := by
  intro law
  have h := law twoLaws (point_admissible 1).2 (point_admissible 0)
    (by norm_num [twoLaws]) (by norm_num [twoLaws]) (by norm_num [twoLaws]) (by norm_num [twoLaws,M1])
  have wrong := (h.1.mp rfl).1
  norm_num [twoLaws,M1] at wrong

def registrationEvidence : Registration resonanceArena (type_of% (@native_resonant_mask_law)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@native_resonant_mask_law, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity resonanceArena.Law measured erased erased_fails
  dependence := _root_.Reg.D5.S3.Geometry.UnitQuaternions.WrongTurnParitySeparation.registrationEvidence.dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@native_resonant_mask_law) (Realization comparisonSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.NativeResonantMaskLaw.native_resonant_mask_law.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.NativeResonantMaskLaw.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨resonanceArena⟩
  objectArena := .source ⟨resonanceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source resonanceArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize comparisonSignature (fun _ e p => observation e p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The selected state picks one of the two proposed half-turn measurements in a fixed comparison.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.NativeResonantMaskLaw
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

end Reg.D5.S3.Geometry.UnitQuaternions.NativeResonantMaskLaw
