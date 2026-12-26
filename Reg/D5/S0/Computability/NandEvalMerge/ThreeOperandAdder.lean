import D5.S0.Computability.NandEvalMerge.ThreeOperandAdder
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Information registration for the 64-bit three-operand adder certificate. -/

set_option autoImplicit false

noncomputable section
namespace Reg.D5.S0.Computability.NandEvalMerge.ThreeOperandAdder
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S0.Computability.NandEvalMerge.Kernel
open _root_.D5.S0.Computability.NandEvalMerge.ThreeOperandAdder

/-! The certificate, read as a function of the width. -/

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => Nat) (fun _ => List Step)
private abbrev arena : Arena where
  signature := signature
  Law r := ∃ s, run true (State.init 192) (r.readout () () 64) = some s ∧ (outs 64).length = 66 ∧
    (∀ p ∈ outs 64, s.find p.1 = s.find p.2) ∧
    ∀ p ∈ outs 64, ∀ env, s.sem env p.1 = s.sem env p.2
private def actual : Realization signature :=
  realize signature (fun _ _ w => steps w) (fun e => nomatch e)
private def erased : Realization signature :=
  realize signature (fun _ _ _ => [.posit 999 999, .posit 999 999]) (fun e => nomatch e)
private theorem erased_fails : ¬ arena.Law erased := by
  intro ⟨s, h, _⟩
  change run true (State.init 192) [.posit 999 999, .posit 999 999] = some s at h
  have hn : (run true (State.init 192) [.posit 999 999, .posit 999 999]).isSome = false := by
    decide +kernel
  rw [h] at hn
  cases hn
private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change steps 0 ≠ steps 1
  intro h
  exact absurd (congrArg List.length h) (by decide)

/- The certificate and the output list are opaque from here on, so that the source bridge
is checked without evaluating them. -/
attribute [local irreducible] steps outs

def source : Registration arena (type_of% (@outputs_equivalent)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@outputs_equivalent, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@outputs_equivalent) (Realization signature) Unit Unit where
  unitName :=
    `D5.S0.Computability.NandEvalMerge.ThreeOperandAdder.outputs_equivalent.__information_unit
  realizationName := `Reg.D5.S0.Computability.NandEvalMerge.ThreeOperandAdder.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ w => steps w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.NandEvalMerge.ThreeOperandAdder
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "fn", "arg", "fn", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/- The registration compiles, but the report leaves it `declared_unresolved` with
`IE-C050 ClosedTruthReadout`, reason `incomplete_closure`, rule
`E8.compiled_expression_depth`: the readout comparison runs past the compiled-expression
depth bound of 256 on this fixed-size statement. No `declared_validated` status is
claimed for `outputs_equivalent`. -/

end Reg.D5.S0.Computability.NandEvalMerge.ThreeOperandAdder
