import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.LaggedRetentionInverse
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

open Filter Topology
noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.LaggedRetentionInverse
open _root_.D5.S3.Observer.Conditioning.LaggedRetentionInverse
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev firstReading := SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def measured : Realization firstReading := realize firstReading (fun _ _ n => n) (fun e => nomatch e)

def erased : Realization firstReading := realize firstReading (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence firstReading measured := by
  intro _
  exact ⟨(), 0, 1, by change (0 : ℝ) ≠ 1; norm_num⟩

abbrev covarianceArena : Arena where
  signature := firstReading
  Law observer := ∀ (a b X Y h₀ h₁ h₂ : ℝ) (_ha : 0<a) (_hb : 0<b),
    ((∃ p : Rates, physical p ∧ lag a b p 1 = X ∧ lag a b p 2 = Y) ↔ feasible a b (observer.readout () () X) Y) ∧
    (∀ p : Rates, physical p → lag a b p 1 = X → lag a b p 2 = Y → fit a b X Y = p) ∧
    (feasible a b X Y →
      let p := fit a b X Y
      let z := span a b X Y/X
      let r := (1+b*z)/(a+b)
      let s := (1-a*z)/(a+b)
      physical p ∧ lag a b p 1 = X ∧ lag a b p 2 = Y ∧
        Y/X^2=1/(a+b)+(a*b/(a+b))*z^2 ∧ p.1=X*r ∧ p.2=s/r ∧
        third h₀ h₁ h₂ p/X^2=cubic h₀ h₁ h₂ z s ∧ lag a b p 3/X^3=a*r^3+b*s^3)

private theorem erased_fails : ¬ covarianceArena.Law erased := by
  intro h
  have e := (h 1 1 2 2 0 0 0 (by norm_num) (by norm_num)).1.mp
    ⟨(1,1), by norm_num [physical,lag]⟩
  exact lt_irrefl (0:ℝ) e.1

def evidence : Registration covarianceArena (type_of% (@lagged_inverse)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@lagged_inverse,erased,erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity covarianceArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@lagged_inverse) (Realization firstReading) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.LaggedRetentionInverse.lagged_inverse.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.LaggedRetentionInverse.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨covarianceArena⟩
  objectArena := .source ⟨covarianceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source covarianceArena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize firstReading (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the observed first-lag covariance.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.LaggedRetentionInverse
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.LaggedRetentionInverse
