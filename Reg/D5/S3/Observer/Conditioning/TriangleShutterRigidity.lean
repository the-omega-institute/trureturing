import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.TriangleShutterRigidity
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.TriangleShutterRigidity
open _root_.D5.S3.Observer.Conditioning.TriangleShutterRigidity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev shutterSignature := SingleDependentReadout.signature Phase (fun _ => Phase) (fun _ => ℝ)

def measured : Realization shutterSignature :=
  realize shutterSignature (fun _ a x => triangle a x) (fun e => nomatch e)

def erased : Realization shutterSignature :=
  realize shutterSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence shutterSignature measured := by
  intro _
  refine ⟨0,0,((1/2 : ℝ) : Phase),?_⟩
  change triangle 0 0 ≠ triangle 0 ((1/2 : ℝ) : Phase)
  have atHalf : ‖((1/2 : ℝ) : Phase)‖ = 1/2 := by
    simpa using AddCircle.norm_half_period_eq (1 : ℝ)
  norm_num [triangle,dist_eq_norm,atHalf]

abbrev shutterArena : Arena where
  signature := shutterSignature
  Law observer := ∀ a, shutterLaw (observer.readout () a)

private theorem erased_fails : ¬shutterArena.Law erased := by
  intro law
  obtain ⟨x,hx⟩ := (law 0).1.1.2.2
  change (0 : ℝ) = 1 at hx
  norm_num at hx

def registrationEvidence : Registration shutterArena (type_of% (@triangle_shutter_rigidity)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@triangle_shutter_rigidity, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity shutterArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@triangle_shutter_rigidity) (Realization shutterSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.TriangleShutterRigidity.triangle_shutter_rigidity.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.TriangleShutterRigidity.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨shutterArena⟩
  objectArena := .source ⟨shutterArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source shutterArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize shutterSignature (fun _ a x => triangle a x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The open source selection identifies the triangle as a function of origin and sampled phase.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.TriangleShutterRigidity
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

end Reg.D5.S3.Observer.Conditioning.TriangleShutterRigidity
