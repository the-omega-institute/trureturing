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
  realize sig (fun _ p y => rampTent p.1 p.2.1 y p.2.2) (fun e => nomatch e)

def erased : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig
  Law V := ∀ {p q x y : ℝ}, 0 ≤ q → q ≤ p → 0 ≤ y →
    max (p * x - q * y) 0 + max (q * x - p * y) 0 - (p + q) * max (x - y) 0 =
      V.readout () ⟨p, q, x⟩ y

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := h (p := 2) (q := 1) (x := 1) (y := 1)
    (by norm_num) (by norm_num) (by norm_num)
  change max ((2 : ℝ) * 1 - 1 * 1) 0 + max (1 * 1 - 2 * 1) 0 -
    (2 + 1) * max (1 - 1) 0 = 0 at bad
  norm_num [max_def] at bad

private theorem dependence : ObservationalDependence sig actual := by
  rintro ⟨⟩
  refine ⟨⟨2, 1, 1⟩, 0, 1, ?_⟩
  change rampTent 2 1 0 1 ≠ rampTent 2 1 1 1
  norm_num [rampTent, max_def, min_def]

def evidence : Registration arena (type_of% @ramp_midpoint_excess_eq_max_min) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ramp_midpoint_excess_eq_max_min, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def rampRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ramp_midpoint_excess_eq_max_min) (Realization sig) Unit Unit where
  unitName := `D5.S3.Weil.Mertens.IntegratedExplicit.RHMangoldtRampTent.ramp_midpoint_excess_eq_max_min.audit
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
  readout := some (realize sig (fun _ p y => rampTent p.1 p.2.1 y p.2.2)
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
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms rampRegistration

end Reg.D5.S3.Weil.Mertens.IntegratedExplicit.RHMangoldtRampTent
