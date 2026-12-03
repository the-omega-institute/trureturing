import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.ProjectedSecondPhase
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.ProjectedSecondPhase
open _root_.D5.S3.Observer.Conditioning.ProjectedSecondPhase
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev reportedProjection := SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def measured : Realization reportedProjection := realize reportedProjection (fun _ _ n => n) (fun e => nomatch e)

def erased : Realization reportedProjection := realize reportedProjection (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence reportedProjection measured := by
  intro _
  exact ⟨(), 0, 1, by change (0 : ℝ) ≠ 1; norm_num⟩

abbrev projectionArena : Arena where
  signature := reportedProjection
  Law observer := ∀ (m S : ℂ) (_hm : ‖m‖ < 1) (y : ℝ),
    (∃ (z w : ℂ) (p : ℝ), ‖z‖ = 1 ∧ ‖w‖ = 1 ∧ 0 < p ∧ p < 1 ∧
      (p:ℂ)*z+(1-(p:ℂ))*w = m ∧ (S*((p:ℂ)*z^2+(1-(p:ℂ))*w^2)).re = y) ↔
      |observer.readout () () y - (S*m^2).re| ≤ ‖S‖*(1-‖m‖^2)

private theorem erased_fails : ¬ projectionArena.Law erased := by
  intro law
  have test := law 0 0 (by simp) 1
  have ok : |erased.readout () () 1 - ((0:ℂ)*0^2).re| ≤ ‖(0:ℂ)‖*(1-‖(0:ℂ)‖^2) := by
    change |(0:ℝ) - ((0:ℂ)*0^2).re| ≤ _
    simp
  obtain ⟨z,w,p,_,_,_,_,_,bad⟩ := test.mpr ok
  simp at bad

def registrationEvidence : Registration projectionArena (type_of% (@projected_iff)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@projected_iff,erased,erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity projectionArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@projected_iff) (Realization reportedProjection) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.ProjectedSecondPhase.projected_iff.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.ProjectedSecondPhase.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨projectionArena⟩
  objectArena := .source ⟨projectionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source projectionArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize reportedProjection (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the measured projection.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.ProjectedSecondPhase
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.ProjectedSecondPhase
