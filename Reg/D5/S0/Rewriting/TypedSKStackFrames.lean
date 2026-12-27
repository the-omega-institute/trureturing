import D5.S0.Rewriting.TypedSKStackFrames
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound readouts of the actual compiler, finite stack operations and
their exact running-time bounds. -/

set_option autoImplicit false

namespace Reg.D5.S0.Rewriting.TypedSKStackCompile

open _root_.Complexity
open _root_.D5.S0.Computability
open _root_.D5.S0.Rewriting.TypedSK (Ty)
open _root_.D5.S0.Rewriting.TypedSKStackCompile
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

namespace FrameAgreement

private abbrev readoutSignature : Signature :=
  signature (Σ _ : List Bool, Σ _ : List Bool, List Bool) (fun _ => Nat)
    (fun _ => Option (Bool × StackMachine.Registers 1))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p fuel => StackMachine.run frameComparison fuel
      ⟨0, pairRegisters (frameBits p.1 ++ p.2.1) (frameBits p.1 ++ p.2.2)⟩)
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨[], [], []⟩, 0, 3, ?_⟩
  intro same
  have done := frameComparison_agree [] [] []
  change (none : Option (Bool × StackMachine.Registers 1)) = _ at same
  have bad := same.trans done
  cases bad

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (payload left right : List Bool),
      O.readout () ⟨payload, left, right⟩ (4 * payload.length + 3) =
        some (true, pairRegisters left right)

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  have bad := law [] [] []
  change (none : Option (Bool × StackMachine.Registers 1)) = some _ at bad
  cases bad

def family : Registration arena (type_of% @frameComparison_agree) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@frameComparison_agree, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@frameComparison_agree) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.frameComparison_agree.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.FrameAgreement.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature
    (fun _ p fuel => StackMachine.run frameComparison fuel
      ⟨0, pairRegisters (frameBits p.1 ++ p.2.1) (frameBits p.1 ++ p.2.2)⟩) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackFrames
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FrameAgreement

namespace FrameComparisonExact

private abbrev readoutSignature : Signature :=
  signature (Σ _ : List Bool, Σ _ : List Bool, Σ _ : List Bool, List Bool) (fun _ => Nat)
    (fun _ => Option (Bool × StackMachine.Registers 1))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p fuel => StackMachine.run frameComparison fuel
      ⟨0, pairRegisters (frameBits p.1 ++ p.2.2.1) (frameBits p.2.1 ++ p.2.2.2)⟩)
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨[], [], [], []⟩, 0, 3, ?_⟩
  intro same
  have done := frameComparison_exact [] [] [] []
  have observed := congrArg (Option.map Prod.fst) same
  change (none : Option Bool) = _ at observed
  have bad := observed.trans done
  cases bad

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (first second left right : List Bool),
      (O.readout () ⟨first, second, left, right⟩ (4 * first.length + 3)).map Prod.fst =
        some (decide (first = second))

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  have bad := law [] [] [] []
  change (none : Option Bool) = some _ at bad
  cases bad

def family : Registration arena (type_of% @frameComparison_exact) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@frameComparison_exact, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@frameComparison_exact) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.frameComparison_exact.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.FrameComparisonExact.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature
    (fun _ p fuel => StackMachine.run frameComparison fuel
      ⟨0, pairRegisters (frameBits p.1 ++ p.2.2.1) (frameBits p.2.1 ++ p.2.2.2)⟩) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackFrames
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FrameComparisonExact

namespace FrameTypeEquality

private abbrev readoutSignature : Signature :=
  signature (Σ _ : Ty, Σ _ : Ty, Σ _ : List Bool, List Bool) (fun _ => Nat)
    (fun _ => Option (Bool × StackMachine.Registers 1))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p fuel => StackMachine.run frameComparison fuel
      ⟨0, pairRegisters (frameBits (typePrefix p.1) ++ p.2.2.1)
        (frameBits (typePrefix p.2.1) ++ p.2.2.2)⟩)
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨.atom 0, .atom 0, [], []⟩, 0, (4 * (typePrefix (.atom 0)).length + 3), ?_⟩
  intro same
  have done := frameComparison_type_eq (.atom 0) (.atom 0) [] []
  have observed := congrArg (Option.map Prod.fst) same
  change (none : Option Bool) = _ at observed
  have bad := observed.trans done
  cases bad

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (a b : Ty) (left right : List Bool),
      (O.readout () ⟨a, b, left, right⟩ (4 * (typePrefix a).length + 3)).map Prod.fst =
        some (decide (a = b))

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  have bad := law (.atom 0) (.atom 0) [] []
  change (none : Option Bool) = some _ at bad
  cases bad

def family : Registration arena (type_of% @frameComparison_type_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@frameComparison_type_eq, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@frameComparison_type_eq) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.frameComparison_type_eq.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.FrameTypeEquality.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature
    (fun _ p fuel => StackMachine.run frameComparison fuel
      ⟨0, pairRegisters (frameBits (typePrefix p.1) ++ p.2.2.1)
        (frameBits (typePrefix p.2.1) ++ p.2.2.2)⟩) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackFrames
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FrameTypeEquality

namespace UnaryAtom

private abbrev readoutSignature : Signature :=
  signature (Σ _ : Nat, Σ _ : List Bool, List Bool) (fun _ => Nat)
    (fun _ => Option (Bool × StackMachine.Registers 1))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p fuel => StackProgram.run (readUnaryPayload true) fuel 0
      (pairRegisters (List.replicate p.1 true ++ false :: p.2.1) p.2.2))
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨0, [], []⟩, 0, 4, ?_⟩
  intro same
  have done := readUnary_atom 0 [] []
  change (none : Option (Bool × StackMachine.Registers 1)) = _ at same
  have bad := same.trans done
  cases bad

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (name : Nat) (rest stack : List Bool),
      O.readout () ⟨name, rest, stack⟩ (2 * name + 4) =
        some (true, pairRegisters rest (typePrefix (.atom name) ++ stack))

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  have bad := law 0 [] []
  change (none : Option (Bool × StackMachine.Registers 1)) = some _ at bad
  cases bad

def family : Registration arena (type_of% @readUnary_atom) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@readUnary_atom, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@readUnary_atom) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.readUnary_atom.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.UnaryAtom.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature
    (fun _ p fuel => StackProgram.run (readUnaryPayload true) fuel 0
      (pairRegisters (List.replicate p.1 true ++ false :: p.2.1) p.2.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackFrames
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end UnaryAtom

namespace UnaryVariable

private abbrev readoutSignature : Signature :=
  signature (Σ _ : Nat, Σ _ : List Bool, List Bool) (fun _ => Nat)
    (fun _ => Option (Bool × StackMachine.Registers 1))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p fuel => StackProgram.run (readUnaryPayload false) fuel 0
      (pairRegisters (List.replicate p.1 true ++ false :: p.2.1) p.2.2))
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨0, [], []⟩, 0, 3, ?_⟩
  intro same
  have done := readUnary_variable 0 [] []
  change (none : Option (Bool × StackMachine.Registers 1)) = _ at same
  have bad := same.trans done
  cases bad

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (index : Nat) (rest stack : List Bool),
      O.readout () ⟨index, rest, stack⟩ (2 * index + 3) =
        some (true, pairRegisters rest (List.replicate index true ++ false :: stack))

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  have bad := law 0 [] []
  change (none : Option (Bool × StackMachine.Registers 1)) = some _ at bad
  cases bad

def family : Registration arena (type_of% @readUnary_variable) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@readUnary_variable, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@readUnary_variable) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.readUnary_variable.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.UnaryVariable.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature
    (fun _ p fuel => StackProgram.run (readUnaryPayload false) fuel 0
      (pairRegisters (List.replicate p.1 true ++ false :: p.2.1) p.2.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackFrames
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end UnaryVariable

end
end Reg.D5.S0.Rewriting.TypedSKStackCompile
