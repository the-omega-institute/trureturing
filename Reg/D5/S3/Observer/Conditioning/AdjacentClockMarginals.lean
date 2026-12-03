import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.AdjacentClockMarginals
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.AdjacentClockMarginals
open _root_.D5.S3.Observer.Conditioning.AdjacentClockMarginals
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev fluxSignature := SingleDependentReadout.signature Unit (fun _ => List (ℝ × ℝ)) (fun _ => ℝ)
def measured : Realization fluxSignature :=
  realize fluxSignature (fun _ _ b => defect b) (fun e => nomatch e)
def erased : Realization fluxSignature :=
  realize fluxSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def unbalanced : List (ℝ × ℝ) := [(1,0)]

private theorem depends : ObservationalDependence fluxSignature measured := by
  intro _
  refine ⟨(), [], unbalanced, ?_⟩
  change defect [] ≠ defect unbalanced
  norm_num [defect, defectFrom, unbalanced]

abbrev fluxArena : Arena where
  signature := fluxSignature
  Law observer := ∀ p : List (ℝ × ℝ), Transport p 0 0 ↔ observer.readout () () p = 0

private theorem erased_fails : ¬ fluxArena.Law erased := by
  intro law
  have impossible := (law unbalanced).2 rfl
  obtain ⟨stay,a,b,_,_,_,h₁,h₂,ha,hb⟩ := impossible
  simp at h₁ h₂
  linarith

def registrationEvidence : Registration fluxArena (type_of% (@transport_iff_zero_defect)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@transport_iff_zero_defect, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity fluxArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@transport_iff_zero_defect) (Realization fluxSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.AdjacentClockMarginals.transport_iff_zero_defect.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.AdjacentClockMarginals.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨fluxArena⟩
  objectArena := .source ⟨fluxArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fluxArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize fluxSignature (fun _ _ b => defect b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the marginal arrays and their computed capacity defect.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.AdjacentClockMarginals
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.AdjacentClockMarginals
