import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.NestedThirdLag
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

/-! # Observational dependence of the third lag -/

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.NestedThirdLag
open _root_.D5.S3.Observer.Conditioning.NestedThirdLag
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev signature := SingleDependentReadout.signature Unit (fun _ => Comparison) (fun _ => ℝ)

def measured : Realization signature :=
  realize signature (fun _ _ x => thirdLag x) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law obs := ∀ x, Separation x (obs.readout () () x)

private def endpoint : Comparison := ⟨⟨1/6,3/2⟩,⟨1/2,1⟩,1⟩

private theorem endpoint_separates {z : ℝ} (h : Separation endpoint z) : 1 < z := by
  have bound := (h (by norm_num [endpoint]) (by norm_num [endpoint]) (by norm_num [endpoint])
    (by norm_num [endpoint]) (by norm_num [endpoint]) (by norm_num [endpoint])).2.2.1
  norm_num [endpoint,moment,fit] at bound
  exact bound

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad : (1 : ℝ) < 0 := endpoint_separates (h endpoint)
  norm_num at bad

private theorem depends : ObservationalDependence signature measured := by
  intro _
  let flat : Comparison := ⟨⟨1/2,1⟩,⟨1/2,1⟩,1⟩
  refine ⟨(),flat,endpoint,?_⟩
  change thirdLag flat ≠ thirdLag endpoint
  have h := endpoint_separates (nested_third_lag endpoint)
  have e : thirdLag flat = 1 := by norm_num [flat,thirdLag,moment,fit]
  linarith

def evidence : Registration arena (type_of% (@nested_third_lag)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@nested_third_lag,erased,erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@nested_third_lag) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.NestedThirdLag.nested_third_lag.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.NestedThirdLag.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => thirdLag x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The producer derives the origin from the outer third lag.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.NestedThirdLag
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

end Reg.D5.S3.Observer.Conditioning.NestedThirdLag
