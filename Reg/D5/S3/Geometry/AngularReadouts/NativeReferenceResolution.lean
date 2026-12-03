import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.AngularReadouts.NativeReferenceResolution
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.AngularReadouts.NativeReferenceResolution
open _root_.D5.S3.Geometry.AngularReadouts.NativeReferenceResolution
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev referenceBudget := SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def measured : Realization referenceBudget := realize referenceBudget (fun _ _ e => squaredLimit e) (fun e => nomatch e)

def erased : Realization referenceBudget := realize referenceBudget (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence referenceBudget measured := by
  intro _
  exact ⟨(), 0, 1, by change squaredLimit 0 ≠ squaredLimit 1; norm_num [squaredLimit]⟩

abbrev referenceArena : Arena where
  signature := referenceBudget
  Law observer := ∀ e : ℝ, ResolutionLaw e (observer.readout () () e)

private theorem erased_fails : ¬ referenceArena.Law erased := by
  intro law
  have witness := (reference_resolution 1 1).2 (by norm_num [squaredLimit])
  have impossible := ((law 1 1).1 witness).2.2.2
  change (1:ℝ)^2 ≤ 0 at impossible
  norm_num at impossible

def registrationEvidence : Registration referenceArena (type_of% (@reference_resolution)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@reference_resolution,erased,erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity referenceArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reference_resolution) (Realization referenceBudget) Unit Unit where
  unitName := `D5.S3.Geometry.AngularReadouts.NativeReferenceResolution.reference_resolution.audit
  realizationName := `Reg.D5.S3.Geometry.AngularReadouts.NativeReferenceResolution.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨referenceArena⟩
  objectArena := .source ⟨referenceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source referenceArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize referenceBudget (fun _ _ e => squaredLimit e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the squared separation limit at the reported error budget.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.NativeReferenceResolution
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

end Reg.D5.S3.Geometry.AngularReadouts.NativeReferenceResolution
