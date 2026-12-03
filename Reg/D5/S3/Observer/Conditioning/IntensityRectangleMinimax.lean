import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.IntensityRectangleMinimax
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.IntensityRectangleMinimax
open _root_.D5.S3.Observer.Conditioning.IntensityRectangleMinimax
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev gapSignature := SingleDependentReadout.signature Unit (fun _ => Rectangle × Install) (fun _ => ℝ)
def measured : Realization gapSignature :=
  realize gapSignature (fun _ _ p => reading p) (fun e => nomatch e)
def erased : Realization gapSignature :=
  realize gapSignature (fun _ _ _ => 1) (fun e => nomatch e)

private def flat : Rectangle := ⟨0,0⟩

private theorem depends : ObservationalDependence gapSignature measured := by
  intro _
  refine ⟨(),(flat,(0,0)),(flat,(1/2,0)),?_⟩
  change reading (flat,(0,0))≠reading (flat,(1/2,0))
  norm_num [reading,worst,leftReading,rightReading,leftPhase,rightPhase,flat,endpoint,
    ← div_eq_mul_inv]
  rw [show Real.pi*(1/2)=Real.pi/2 by ring,Real.sin_pi_div_two]
  norm_num

abbrev gapArena : Arena where
  signature := gapSignature
  Law observer := ∀ (p : Rectangle), p.d∈Set.Icc (0:ℝ) (1/2) → p.s∈Set.Icc (0:ℝ) (1/2) →
    rectangleLaw (observer.readout () ()) p

private theorem erased_fails : ¬gapArena.Law erased := by
  intro law
  have impossible := (law flat (by norm_num [flat,Set.mem_Icc]) (by norm_num [flat,Set.mem_Icc])).2.1
  change (1:ℝ)=gap flat at impossible
  norm_num [gap,flat] at impossible

def registrationEvidence : Registration gapArena (type_of% (@rectangle_discrepancy_minimum)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@rectangle_discrepancy_minimum, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity gapArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rectangle_discrepancy_minimum) (Realization gapSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.IntensityRectangleMinimax.rectangle_discrepancy_minimum.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.IntensityRectangleMinimax.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨gapArena⟩
  objectArena := .source ⟨gapArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source gapArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize gapSignature (fun _ _ p => reading p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the largest of the four intensity differences at the rectangle and installation.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.IntensityRectangleMinimax
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","fn","arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.IntensityRectangleMinimax
