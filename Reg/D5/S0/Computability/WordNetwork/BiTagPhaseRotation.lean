import D5.S0.Computability.WordNetwork.BiTagPhaseRotation
import Reg.Support.BiTagPhase.RotationLayouts
import Reg.Support.BiTagPhase.PhaseReadouts

set_option autoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.BiTagPhases

open _root_.D5.S0.Computability.WordNetwork
open BiTagInput
open _root_.D5.S0.Computability.WordNetwork.TerminalOnlyObstruction (afterMoves)
open _root_.D5.S0.Computability.WordNetwork.BiTagPhases
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

open PhaseReadouts

private def rotatingInput : Input 1 2 :=
  { workingInput with
    beforeTag := [0]
    afterTag := []
    hasLetter := Or.inl (by simp) }

namespace SynchronizedRotation

private abbrev arena : Arena where
  signature := moveSignature
  Law R := ∀ {q h : Nat} (p : Input q h) (c : Configuration)
    (a : Fin q) (tail : List (Fin q)) (tags : 2 ≤ h) (before : p.beforeTag = a :: tail)
    (sync : Synchronized p c),
    let next := { p with
      beforeTag := tail
      afterTag := p.afterTag ++ [a]
      hasLetter := Or.inr (by simp) }
    ∃ fuel after, 0 < fuel ∧ R.readout () c fuel = some after ∧ Synchronized next after ∧
      ∀ n, n ≤ fuel → Complexity.run biTagReference n c = none

private theorem absent_fails : ¬ arena.Law moveAbsent := by
  intro law
  obtain ⟨_, after, _, impossible, _, _⟩ := law rotatingInput (load rotatingInput)
    0 [] (by decide) rfl (load_synchronized rotatingInput)
  change (none : Option Configuration) = some after at impossible
  cases impossible

def family : Registration arena (type_of% @synchronized_rotation) where
  actual := moveActual
  bridge := Iff.rfl
  variation := ⟨@synchronized_rotation, moveAbsent, absent_fails⟩
  sensitivity := sensitivity arena.Law moveActual moveAbsent absent_fails
  dependence := moveDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@synchronized_rotation) (Realization moveSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.synchronized_rotation.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.SynchronizedRotation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize moveSignature
    (fun _ c fuel => afterMoves fuel c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhaseRotation
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "body", "arg", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SynchronizedRotation

namespace RotationLayouts

open PhaseCounting

namespace IntercalateReverse

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@intercalate_rev) (Realization reverseSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.intercalate_rev.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.RotationLayouts.IntercalateReverse.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize reverseSignature (fun _ _ xs => xs.reverse) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhaseRotation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IntercalateReverse

namespace DividersJoin

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@dividers_join) (Realization dividersSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.dividers_join.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.RotationLayouts.DividersJoin.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize dividersSignature (fun _ rows suffix => dividers suffix rows) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhaseRotation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DividersJoin

namespace DividersAppendSuffix

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@dividers_append_suffix) (Realization dividersSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.dividers_append_suffix.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.RotationLayouts.DividersAppendSuffix.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize dividersSignature (fun _ rows suffix => dividers suffix rows) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhaseRotation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DividersAppendSuffix

namespace EvenDividerAppend

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@EvenDividerText.append) (Realization wordAppendSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.EvenDividerText.append.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.RotationLayouts.EvenDividerAppend.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize wordAppendSignature (fun _ first second => first ++ second)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhaseRotation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EvenDividerAppend

namespace EvenDividerIntercalate

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@EvenDividerText.intercalate) (Realization intercalateSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.EvenDividerText.intercalate.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.RotationLayouts.EvenDividerIntercalate.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize intercalateSignature (fun _ gap rows => gap.intercalate rows) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhaseRotation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EvenDividerIntercalate

namespace ReverseActionEven

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reverse_action_even) (Realization reverseSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.reverse_action_even.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.RotationLayouts.ReverseActionEven.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize reverseSignature (fun _ _ xs => xs.reverse) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhaseRotation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ReverseActionEven

namespace ReverseLetterEven

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reverse_letter_even) (Realization reverseSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.reverse_letter_even.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.RotationLayouts.ReverseLetterEven.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize reverseSignature (fun _ _ xs => xs.reverse) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhaseRotation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ReverseLetterEven

namespace EvenDividersCount

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@even_dividers_count) (Realization dividerCount) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.even_dividers_count.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.RotationLayouts.EvenDividersCount.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize dividerCount (fun _ _ word => countDividers word) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhaseRotation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EvenDividersCount

end RotationLayouts

end
end Reg.D5.S0.Computability.WordNetwork.BiTagPhases
