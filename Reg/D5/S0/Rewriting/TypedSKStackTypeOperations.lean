import D5.S0.Rewriting.TypedSKStackTypeOperations
import Reg.D5.S0.Rewriting.TypedSKStackCompile
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Reg.Support.BinaryMachineAudit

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
open _root_.Reg.Support.BinaryMachineAudit (no_zero_exec)
open LeanInformationAudit

noncomputable section

namespace TypeApplicationArrow

private abbrev readoutSignature : Signature :=
  signature (Σ _ : Ty, Σ _ : Ty, Σ _ : Ty, Σ _ : List Bool, List Bool) (fun _ => Nat)
    (fun _ => Option (Bool × StackMachine.Registers 2))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p fuel => StackProgram.run typeApplicationProgram fuel typeApplicationProgram.start
      (segmentSlots (typePrefix (.arr p.1 p.2.1) ++ p.2.2.2.1)
        (typePrefix p.2.2.1 ++ p.2.2.2.2) []))
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨.atom 0, .atom 0, .atom 0, [], []⟩, 0, (prefixCost (.atom 0) + 4), ?_⟩
  intro same
  have done := (typeApplication_arrow (.atom 0) (.atom 0) (.atom 0) [] []).1
  have observed := congrArg (Option.map Prod.fst) same
  change (none : Option Bool) = _ at observed
  have bad := observed.trans done
  cases bad

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (domain codomain argument : Ty) (xs ys : List Bool),
      let fuel := prefixCost domain + 4
      let result := O.readout () ⟨domain, codomain, argument, xs, ys⟩ fuel
      result.map Prod.fst = some (decide (domain = argument)) ∧
        (domain = argument →
          result = some (true, segmentSlots (typePrefix codomain ++ xs) ys []))

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  have bad := (law (.atom 0) (.atom 0) (.atom 0) [] []).1
  change (none : Option Bool) = some _ at bad
  cases bad

def family : Registration arena (type_of% @typeApplication_arrow) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@typeApplication_arrow, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@typeApplication_arrow) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.typeApplication_arrow.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.TypeApplicationArrow.family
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
    (fun _ p fuel => StackProgram.run typeApplicationProgram fuel typeApplicationProgram.start
      (segmentSlots (typePrefix (.arr p.1 p.2.1) ++ p.2.2.2.1)
        (typePrefix p.2.2.1 ++ p.2.2.2.2) [])) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackTypeOperations
    definition := none
    coordinates := #[0, 1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TypeApplicationArrow

namespace TypeApplicationAtom

private abbrev readoutSignature : Signature :=
  signature (Σ _ : Nat, Σ _ : List Bool, List Bool) (fun _ => Nat)
    (fun _ => Option (Bool × StackMachine.Registers 2))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p fuel => StackProgram.run typeApplicationProgram fuel typeApplicationProgram.start
      (segmentSlots (typePrefix (.atom p.1) ++ p.2.1) p.2.2 []))
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨0, [], []⟩, 0, 2, ?_⟩
  intro same
  have done := typeApplication_atom 0 [] []
  have observed := congrArg (Option.map Prod.fst) same
  change (none : Option Bool) = _ at observed
  have bad := observed.trans done
  cases bad

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (name : Nat) (xs argument : List Bool),
      (O.readout () ⟨name, xs, argument⟩ 2).map Prod.fst = some false

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  have bad := law 0 [] []
  change (none : Option Bool) = some _ at bad
  cases bad

def family : Registration arena (type_of% @typeApplication_atom) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@typeApplication_atom, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@typeApplication_atom) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.typeApplication_atom.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.TypeApplicationAtom.family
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
    (fun _ p fuel => StackProgram.run typeApplicationProgram fuel typeApplicationProgram.start
      (segmentSlots (typePrefix (.atom p.1) ++ p.2.1) p.2.2 [])) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackTypeOperations
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TypeApplicationAtom

namespace ArrowExecution

private abbrev arena : Arena where
  signature := costSignature
  Law O := ∀ (a b : Ty) (stack : List Bool),
      ∃ steps, steps ≤ O.readout () ()
        (prefixCost a + prefixCost b + 2 * ((typePrefix a).length + (typePrefix b).length)) ∧
        StackProgram.Exec typeArrowProgram typeArrowProgram.start
          (arrowSlots (typePrefix b ++ (typePrefix a ++ stack)) [] [] []) steps
          (true, arrowSlots (typePrefix (.arr a b) ++ stack) [] [] [])

private theorem replacement_fails : ¬ arena.Law costErased := by
  intro law
  obtain ⟨steps, bound, run⟩ := law (.atom 0) (.atom 0) []
  exact noExecAtZeroBound bound run

def family : Registration arena (type_of% @typeArrow_exec) where
  actual := costActual 12
  bridge := Iff.rfl
  variation := ⟨@typeArrow_exec, costErased, replacement_fails⟩
  sensitivity := sensitivity arena.Law (costActual 12) costErased replacement_fails
  dependence := costDepends 12
    (prefixCost (.atom 0) + prefixCost (.atom 0) +
      2 * ((typePrefix (.atom 0)).length + (typePrefix (.atom 0)).length))
    (prefixCost (.atom 1) + prefixCost (.atom 0) +
      2 * ((typePrefix (.atom 1)).length + (typePrefix (.atom 0)).length))
    (by decide +kernel)

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@typeArrow_exec) (Realization costSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.typeArrow_exec.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.ArrowExecution.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize costSignature
    (fun _ _ n => n + 12) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackTypeOperations
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ArrowExecution

namespace KExecution

private abbrev arena : Arena where
  signature := costSignature
  Law O := ∀ (a b : Ty) (stack : List Bool),
      StackProgram.Exec typeKProgram typeKProgram.start
        (arrowSlots stack (typePrefix a) (typePrefix b) [])
        (O.readout () () (10 * (typePrefix a).length + 5 * (typePrefix b).length))
        (true, arrowSlots (typePrefix (.arr a (.arr b a)) ++ stack) (typePrefix a) (typePrefix b) [])

private theorem replacement_fails : ¬ arena.Law costErased := by
  intro law
  have bad := law (.atom 0) (.atom 0) []
  exact no_zero_exec bad

def family : Registration arena (type_of% @typeK_exec) where
  actual := costActual 16
  bridge := Iff.rfl
  variation := ⟨@typeK_exec, costErased, replacement_fails⟩
  sensitivity := sensitivity arena.Law (costActual 16) costErased replacement_fails
  dependence := costDepends 16
    (10 * (typePrefix (.atom 0)).length + 5 * (typePrefix (.atom 0)).length)
    (10 * (typePrefix (.atom 1)).length + 5 * (typePrefix (.atom 0)).length)
    (by decide +kernel)

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@typeK_exec) (Realization costSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.typeK_exec.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.KExecution.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize costSignature
    (fun _ _ n => n + 16) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackTypeOperations
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end KExecution

namespace SExecution

private abbrev arena : Arena where
  signature := costSignature
  Law O := ∀ (a b c : Ty) (stack : List Bool),
      StackProgram.Exec typeSProgram typeSProgram.start
        (sSlots stack (typePrefix a) (typePrefix b) (typePrefix c))
        (O.readout () ()
          (15 * (typePrefix a).length + 10 * ((typePrefix b).length + (typePrefix c).length)))
        (true, sSlots (typePrefix (.arr (.arr a (.arr b c)) (.arr (.arr a b) (.arr a c))) ++ stack)
          (typePrefix a) (typePrefix b) (typePrefix c))

private theorem replacement_fails : ¬ arena.Law costErased := by
  intro law
  have bad := law (.atom 0) (.atom 0) (.atom 0) []
  exact no_zero_exec bad

def family : Registration arena (type_of% @typeS_exec) where
  actual := costActual 40
  bridge := Iff.rfl
  variation := ⟨@typeS_exec, costErased, replacement_fails⟩
  sensitivity := sensitivity arena.Law (costActual 40) costErased replacement_fails
  dependence := costDepends 40
    (15 * (typePrefix (.atom 0)).length +
      10 * ((typePrefix (.atom 0)).length + (typePrefix (.atom 0)).length))
    (15 * (typePrefix (.atom 1)).length +
      10 * ((typePrefix (.atom 0)).length + (typePrefix (.atom 0)).length))
    (by decide +kernel)

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@typeS_exec) (Realization costSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.typeS_exec.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.SExecution.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize costSignature
    (fun _ _ n => n + 40) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackTypeOperations
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SExecution

namespace StackApplyArrow

private abbrev arena : Arena where
  signature := costSignature
  Law O := ∀ (argument domain codomain : Ty) (stack : List Bool),
      ∃ steps out, steps ≤ O.readout () ()
        (prefixCost argument + prefixCost domain + 2 * (typePrefix argument).length) ∧
        StackProgram.Exec typeStackApply typeStackApply.start
          (arrowSlots (typePrefix argument ++ (typePrefix (.arr domain codomain) ++ stack)) [] [] [])
          steps (decide (domain = argument), out) ∧
        (domain = argument → out = arrowSlots (typePrefix codomain ++ stack) [] [] [])

private theorem replacement_fails : ¬ arena.Law costErased := by
  intro law
  obtain ⟨steps, result, bound, run, _⟩ := law (.atom 0) (.atom 0) (.atom 0) []
  exact noExecAtZeroBound bound run

def family : Registration arena (type_of% @typeStackApply_arrow) where
  actual := costActual 9
  bridge := Iff.rfl
  variation := ⟨@typeStackApply_arrow, costErased, replacement_fails⟩
  sensitivity := sensitivity arena.Law (costActual 9) costErased replacement_fails
  dependence := costDepends 9
    (prefixCost (.atom 0) + prefixCost (.atom 0) + 2 * (typePrefix (.atom 0)).length)
    (prefixCost (.atom 1) + prefixCost (.atom 0) + 2 * (typePrefix (.atom 1)).length)
    (by decide +kernel)

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@typeStackApply_arrow) (Realization costSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.typeStackApply_arrow.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.StackApplyArrow.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize costSignature
    (fun _ _ n => n + 9) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackTypeOperations
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end StackApplyArrow

namespace StackApplyAtom

private abbrev arena : Arena where
  signature := costSignature
  Law O := ∀ (argument : Ty) (name : Nat) (stack : List Bool),
      ∃ steps out, steps ≤ O.readout () () (prefixCost argument + 2 * (typePrefix argument).length) ∧
        StackProgram.Exec typeStackApply typeStackApply.start
          (arrowSlots (typePrefix argument ++ (typePrefix (.atom name) ++ stack)) [] [] [])
          steps (false, out)

private theorem replacement_fails : ¬ arena.Law costErased := by
  intro law
  obtain ⟨steps, result, bound, run⟩ := law (.atom 0) 0 []
  exact noExecAtZeroBound bound run

def family : Registration arena (type_of% @typeStackApply_atom) where
  actual := costActual 7
  bridge := Iff.rfl
  variation := ⟨@typeStackApply_atom, costErased, replacement_fails⟩
  sensitivity := sensitivity arena.Law (costActual 7) costErased replacement_fails
  dependence := costDepends 7
    (prefixCost (.atom 0) + 2 * (typePrefix (.atom 0)).length)
    (prefixCost (.atom 1) + 2 * (typePrefix (.atom 1)).length)
    (by decide +kernel)

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@typeStackApply_atom) (Realization costSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKStackCompile.typeStackApply_atom.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKStackCompile.StackApplyAtom.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize costSignature
    (fun _ _ n => n + 7) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKStackTypeOperations
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end StackApplyAtom

end
end Reg.D5.S0.Rewriting.TypedSKStackCompile
