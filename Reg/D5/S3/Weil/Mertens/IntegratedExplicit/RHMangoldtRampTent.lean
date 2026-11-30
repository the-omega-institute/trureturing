import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Weil.Mertens.IntegratedExplicit.RHMangoldtRampTent
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.NormNum

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Weil.Mertens.IntegratedExplicit.RHMangoldtRampTent

open _root_.D5.S3.Weil.Mertens.IntegratedExplicit.RHMangoldtRampTent
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.Reg.Support

abbrev Params := Σ _ : ℝ, Σ _ : ℝ, ℝ
abbrev sig := SingleDependentReadout.signature Params (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization sig :=
  realize sig (fun _ p y => excess p.1 p.2.1 y p.2.2) (fun e => nomatch e)

def erased : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig
  Law V := ∀ (p q y x : ℝ),
    (V.readout () ⟨p,q,y⟩ x = rampTent p q y x +
      max (-max (p*x-q*y) (p*y-q*x)) 0 + max (-(p+q)) 0 * |x-y|) ∧
    ((∀ z : ℝ, excess p q z y = rampTent p q y z) ↔
      0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ (p-q)*y)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := (h 2 1 1 1).1
  norm_num [erased, realize, rampTent, max_def, min_def] at bad

private theorem dependence : ObservationalDependence sig actual := by
  rintro ⟨⟩
  refine ⟨⟨2, 1, 1⟩, 0, 1, ?_⟩
  change excess 2 1 0 1 ≠ excess 2 1 1 1
  norm_num [excess, max_def]

def evidence : Registration arena (type_of% @ramp_midpoint_excess_and_uniform_domain) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ramp_midpoint_excess_and_uniform_domain, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def rampRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ramp_midpoint_excess_and_uniform_domain) (Realization sig) Unit Unit where
  unitName := `D5.S3.Weil.Mertens.IntegratedExplicit.RHMangoldtRampTent.ramp_midpoint_excess_and_uniform_domain.audit
  realizationName := `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.RHMangoldtRampTent.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p y => excess p.1 p.2.1 y p.2.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Mertens.IntegratedExplicit.RHMangoldtRampTent
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms rampRegistration

end Reg.D5.S3.Weil.Mertens.IntegratedExplicit.RHMangoldtRampTent
