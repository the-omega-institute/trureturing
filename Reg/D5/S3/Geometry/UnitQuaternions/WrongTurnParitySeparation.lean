import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.UnitQuaternions.WrongTurnParitySeparation
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.UnitQuaternions.WrongTurnParitySeparation
open _root_.D5.S3.Geometry.UnitQuaternions.WrongTurnParitySeparation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit
open MeasureTheory
open _root_.D5.S3.Geometry.UnitQuaternions.PrimeFlipMountIdentification.PrimeMixture (M1)

abbrev comparisonSignature :=
  SingleDependentReadout.signature Comparison (fun _ => Bool) (fun _ => Reading)

def measured : Realization comparisonSignature :=
  realize comparisonSignature (fun _ e p => observation e p) (fun e => nomatch e)

def erased : Realization comparisonSignature :=
  realize comparisonSignature (fun _ _ _ => ⟨0,0,0,0⟩) (fun e => nomatch e)

private def twoLaws : Comparison := ⟨⟨1,1,1⟩, Measure.dirac 1, Measure.dirac 0⟩

private theorem point_admissible (x : ℝ) : admissible (Measure.dirac x) :=
  ⟨integrable_dirac (by simp), integrable_dirac (by simp)⟩

private theorem depends : ObservationalDependence comparisonSignature measured := by
  intro _
  refine ⟨twoLaws,true,false,?_⟩
  intro h
  change observation twoLaws true = observation twoLaws false at h
  have actual := wrong_turn_parity_separation twoLaws (point_admissible 1) (point_admissible 0)
  have hp := congrArg Reading.parity h
  rw [actual.1,actual.2.1] at hp
  norm_num [twoLaws,M1] at hp

abbrev comparisonArena : Arena where
  signature := comparisonSignature
  Law observer := ∀ e, comparisonLaw e (observer.readout () e)

private theorem erased_fails : ¬comparisonArena.Law erased := by
  intro law
  have hp := (law twoLaws (point_admissible 1) (point_admissible 0)).1
  change (0:ℝ) = _ at hp
  norm_num [twoLaws,M1] at hp

def registrationEvidence : Registration comparisonArena (type_of% (@wrong_turn_parity_separation)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@wrong_turn_parity_separation, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity comparisonArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@wrong_turn_parity_separation) (Realization comparisonSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.WrongTurnParitySeparation.wrong_turn_parity_separation.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.WrongTurnParitySeparation.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨comparisonArena⟩
  objectArena := .source ⟨comparisonArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source comparisonArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize comparisonSignature (fun _ e p => observation e p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The selected state picks one of the two proposed half-turn measurements in a fixed comparison.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.WrongTurnParitySeparation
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

end Reg.D5.S3.Geometry.UnitQuaternions.WrongTurnParitySeparation
