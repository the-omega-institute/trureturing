import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.TwoLevelContrastRadius
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.TwoLevelContrastRadius
open _root_.D5.S3.Observer.Conditioning.TwoLevelContrastRadius
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev radiusSignature := SingleDependentReadout.signature ℕ Trial (fun _ => ℝ)
def measured : Realization radiusSignature :=
  realize radiusSignature (fun _ _ p => error p) (fun e => nomatch e)
def erased : Realization radiusSignature :=
  realize radiusSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def point (a : Phase) : Trial 1 := ⟨fun _ => false,fun _ => 0,{0},a,0⟩

private theorem point_error (a : Phase) : error (point a) = ‖a‖ := by
  change (({0}:Finset (Fin 1)).sup fun _ => nndist (a+0) (0:Phase) : NNReal) = (‖a‖:ℝ)
  simp

private theorem half_norm : ‖(((1/2:ℝ) : Phase))‖ = (1/2:ℝ) := by
  simpa using AddCircle.norm_half_period_eq (1:ℝ)

private theorem depends : ObservationalDependence radiusSignature measured := by
  intro _
  refine ⟨1,point 0,point ((1/2:ℝ) : Phase),?_⟩
  change error (point 0) ≠ error (point ((1/2:ℝ) : Phase))
  rw [point_error,point_error,half_norm,norm_zero]
  norm_num

abbrev radiusArena : Arena where
  signature := radiusSignature
  Law observer := ∀ {n : ℕ} (t : Trial n) (d : ℝ),
    error (shift t d) ≤ observer.readout () n t + |d-t.contrast|/2 ∧
    ∀ p : Protocol n, (∃ menu, p.allows (fun _ => 0) menu) →
      (∀ e ∈ feasible p (1/2), (1/4:ℝ) ≤ e) →
      0 ≤ d → d ≤ 1/2 → IsLeast (feasible p d) (d/2)

private theorem erased_fails : ¬radiusArena.Law erased := by
  intro law
  let a : Phase := ((1/2:ℝ) : Phase)
  have bad := (law (point a) 0).1
  have same : shift (point a) 0 = point a := by simp [shift,point]
  change error (shift (point a) 0) ≤ (0:ℝ)+|0-0|/2 at bad
  rw [same,point_error] at bad
  dsimp [a] at bad
  rw [half_norm] at bad
  norm_num at bad

def registrationEvidence : Registration radiusArena (type_of% (@two_level_fit_radius)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@two_level_fit_radius, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity radiusArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_level_fit_radius) (Realization radiusSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.TwoLevelContrastRadius.two_level_fit_radius.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.TwoLevelContrastRadius.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨radiusArena⟩
  objectArena := .source ⟨radiusArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source radiusArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize radiusSignature (fun _ _ p => error p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the largest circular angular residual on the supplied retained menu.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.TwoLevelContrastRadius
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","fn","arg","arg","fn","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev endpointArena : Arena where
  signature := radiusSignature
  Law observer := ∀ {n : ℕ} (t : Trial n) (d : ℝ),
    error (shift t d) ≤ observer.readout () n t + |d-t.contrast|/2 ∧
    ∀ p : Protocol n,
      ((0 : ℝ) ∈ feasible p 0 ∧ ∀ e ∈ feasible p (1/2), (1/4 : ℝ) ≤ e) ↔
      (∀ s : ℝ, 0 ≤ s → s ≤ 1/2 → IsLeast (feasible p s) (s/2))

private theorem erased_fails_endpoint : ¬endpointArena.Law erased := by
  intro law
  let a : Phase := ((1/2:ℝ) : Phase)
  have bad := (law (point a) 0).1
  have same : shift (point a) 0 = point a := by simp [shift,point]
  change error (shift (point a) 0) ≤ (0:ℝ)+|0-0|/2 at bad
  rw [same,point_error] at bad
  dsimp [a] at bad
  rw [half_norm] at bad
  norm_num at bad

def endpointRegistrationEvidence : Registration endpointArena (type_of% (@two_level_fit_radius_endpoints)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@two_level_fit_radius_endpoints, erased, erased_fails_endpoint⟩
  sensitivity := SingleDependentReadout.sensitivity endpointArena.Law measured erased erased_fails_endpoint
  dependence := depends

def endpointAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_level_fit_radius_endpoints) (Realization radiusSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.TwoLevelContrastRadius.two_level_fit_radius_endpoints.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.TwoLevelContrastRadius.endpointRegistrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨endpointArena⟩
  objectArena := .source ⟨endpointArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source endpointArena ⟨endpointRegistrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize radiusSignature (fun _ _ p => error p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.TwoLevelContrastRadius
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","fn","arg","arg","fn","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.TwoLevelContrastRadius
