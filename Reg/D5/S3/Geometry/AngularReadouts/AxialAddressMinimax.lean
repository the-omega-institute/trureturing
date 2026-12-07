import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.AngularReadouts.AxialAddressMinimax
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

/-! # Observational dependence of the optimal angular error -/

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.AngularReadouts.AxialAddressMinimax
open _root_.D5.S3.Geometry.AngularReadouts.AxialAddressMinimax
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev signature := SingleDependentReadout.signature Unit (fun _ => Calibration) (fun _ => ℝ)

def measured : Realization signature :=
  realize signature (fun _ _ x => minimumError x) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law obs := ∀ x, DistanceLaw x (obs.readout () () x)

private def rationalWaist : Calibration := ⟨144/745,65/756,0⟩
private def identicalRoutes : Calibration := ⟨0,0,0⟩

private theorem rational_readout : minimumError rationalWaist = 2425135680/331500729121 := by
  norm_num [minimumError,rationalWaist,threshold,shape,normFactor,max_def]

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have possible := ((law rationalWaist) 0).2 ⟨by norm_num [rationalWaist],by rfl⟩
  have bound := ((axial_address_minimax rationalWaist 0).1 possible).2
  rw [rational_readout] at bound
  norm_num at bound

private theorem depends : ObservationalDependence signature measured := by
  intro _
  refine ⟨(),identicalRoutes,rationalWaist,?_⟩
  change minimumError identicalRoutes ≠ minimumError rationalWaist
  rw [rational_readout]
  norm_num [minimumError,identicalRoutes,threshold,shape,normFactor]

def evidence : Registration arena (type_of% (@axial_address_minimax)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@axial_address_minimax,erased,erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@axial_address_minimax) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.AngularReadouts.AxialAddressMinimax.axial_address_minimax.audit
  realizationName := `Reg.D5.S3.Geometry.AngularReadouts.AxialAddressMinimax.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => minimumError x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The producer derives the origin from the minimum attainable angular error.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.AxialAddressMinimax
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

abbrev slopeReading := SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def trueSlope : Realization slopeReading := realize slopeReading (fun _ _ x => x) (fun e => nomatch e)

def zeroSlope : Realization slopeReading := realize slopeReading (fun _ _ _ => 0) (fun e => nomatch e)

private theorem slopeDepends : ObservationalDependence slopeReading trueSlope := by
  intro _
  exact ⟨(), 0, 1, by change (0 : ℝ) ≠ 1; norm_num⟩

abbrev exposureArena : Arena where
  signature := slopeReading
  Law obs := ∀ t s : ℝ, ExposureBounds t (obs.readout () () s) (threshold t s)

private theorem zeroSlopeFails : ¬ exposureArena.Law zeroSlope := by
  intro law
  let P : Address → ℝ := fun w => if w = (0,0) then 1 else 0
  have prob : Probability P := ⟨fun w => by dsimp [P]; split <;> norm_num, by classical simp [P]⟩
  have identical (h : Four) (_ : 0 < h.square) :
      |readout P 0 h - readout P 0 h| ≤ 0 := by simp
  have bad := (law 0 1).1 P P 0 prob prob identical identical
  norm_num [threshold,shape,normFactor] at bad

def exposureEvidence : Registration exposureArena (type_of% (@two_exposure_bounds)) where
  actual := trueSlope
  bridge := Iff.rfl
  variation := ⟨@two_exposure_bounds,zeroSlope,zeroSlopeFails⟩
  sensitivity := SingleDependentReadout.sensitivity exposureArena.Law trueSlope zeroSlope zeroSlopeFails
  dependence := slopeDepends

def exposureAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_exposure_bounds) (Realization slopeReading) Unit Unit where
  unitName := `D5.S3.Geometry.AngularReadouts.AxialAddressMinimax.two_exposure_bounds.audit
  realizationName := `Reg.D5.S3.Geometry.AngularReadouts.AxialAddressMinimax.exposureEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨exposureArena⟩
  objectArena := .source ⟨exposureArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source exposureArena ⟨exposureEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize slopeReading (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the terminal slope of the second compared route.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.AxialAddressMinimax
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end Reg.D5.S3.Geometry.AngularReadouts.AxialAddressMinimax
