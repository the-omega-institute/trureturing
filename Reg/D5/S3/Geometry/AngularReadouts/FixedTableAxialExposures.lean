import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.AngularReadouts.FixedTableAxialExposures
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

/-! # Observational dependence of the optimal angular error -/

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.AngularReadouts.FixedTableAxialExposures
open _root_.D5.S3.Geometry.AngularReadouts.FixedTableAxialExposures
open _root_.D5.S3.Geometry.AngularReadouts.AxialAddressMinimax
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev signature := SingleDependentReadout.signature Unit (fun _ => Calibration) (fun _ => ℝ)

def measured : Realization signature :=
  realize signature (fun _ _ x => jointMinimum x) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law obs := ∀ x, JointLaw x (obs.readout () () x)

private def rationalWaist : Calibration := ⟨144/745,65/756,1⟩
private def identicalRoutes : Calibration := ⟨0,0,0⟩

private theorem rational_readout : jointMinimum rationalWaist = 1616757120/331500729121 := by
  norm_num [jointMinimum,rationalWaist,threshold,shape,normFactor,max_def]

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have possible := ((law rationalWaist) 0).2 ⟨by norm_num [rationalWaist],by rfl⟩
  have bound := ((fixed_table_exposure_law rationalWaist 0).1 possible).2
  rw [rational_readout] at bound
  norm_num at bound

private theorem depends : ObservationalDependence signature measured := by
  intro _
  refine ⟨(),identicalRoutes,rationalWaist,?_⟩
  change jointMinimum identicalRoutes ≠ jointMinimum rationalWaist
  rw [rational_readout]
  norm_num [jointMinimum,identicalRoutes,threshold,shape,normFactor]

def evidence : Registration arena (type_of% (@fixed_table_exposure_law)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@fixed_table_exposure_law,erased,erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixed_table_exposure_law) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.AngularReadouts.FixedTableAxialExposures.fixed_table_exposure_law.audit
  realizationName := `Reg.D5.S3.Geometry.AngularReadouts.FixedTableAxialExposures.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => jointMinimum x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The producer derives the origin from the minimum attainable angular error.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.FixedTableAxialExposures
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.AngularReadouts.FixedTableAxialExposures
