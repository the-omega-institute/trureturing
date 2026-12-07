import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.TwoQuadraturePhaseFit
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

open Filter Topology
noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.TwoQuadraturePhaseFit
open _root_.D5.S3.Observer.Conditioning.TwoQuadraturePhaseFit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev radiusReference := SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def measured : Realization radiusReference := realize radiusReference (fun _ _ n => n) (fun e => nomatch e)

def erased : Realization radiusReference := realize radiusReference (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence radiusReference measured := by
  intro _
  exact ⟨(), 0, 1, by change (0 : ℝ) ≠ 1; norm_num⟩

abbrev phaseArena : Arena where
  signature := radiusReference
  Law observer := ∀ (a b c d l h s t R : ℝ) (_hd : a*d-b*c≠0) (_lh : l≤h) (_st : s≤t),
    (∃ x y, x^2+y^2=observer.readout () () R ∧ inBox l h s t (a*x+b*y) (c*x+d*y)) ↔
    (∃ u v, lowerChoice a b c d l h s t u v ∧ radius a b c d u v≤(a*d-b*c)^2*R) ∧
    (∃ u v, corner l h s t u v ∧ (a*d-b*c)^2*R≤radius a b c d u v)

private theorem erased_fails : ¬ phaseArena.Law erased := by
  intro law
  have hd : (1:ℝ)*1-0*0≠0 := by norm_num
  have exactFit : ∃ x y : ℝ, x^2+y^2=1 ∧ inBox 1 1 0 0 (1*x+0*y) (0*x+1*y) :=
    ⟨1,0,by norm_num,by norm_num [inBox]⟩
  have criterion := (uncertainty_rectangle 1 0 0 1 1 1 0 0 1 hd le_rfl le_rfl).mp exactFit
  obtain ⟨x,y,energy,box⟩ := (law 1 0 0 1 1 1 0 0 1 hd le_rfl le_rfl).mpr criterion
  change x^2+y^2=0 at energy
  have xx : x=1 := by simpa [inBox] using box.1
  rw [xx] at energy
  nlinarith [sq_nonneg y]

def registrationEvidence : Registration phaseArena (type_of% (@uncertainty_rectangle)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@uncertainty_rectangle,erased,erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity phaseArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@uncertainty_rectangle) (Realization radiusReference) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.TwoQuadraturePhaseFit.uncertainty_rectangle.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.TwoQuadraturePhaseFit.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨phaseArena⟩
  objectArena := .source ⟨phaseArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source phaseArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize radiusReference (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the reported squared radius.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.TwoQuadraturePhaseFit
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","body","fn","arg","arg","body","arg","body","fn","arg","arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.TwoQuadraturePhaseFit
